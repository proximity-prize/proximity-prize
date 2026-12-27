import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.BandChoice73
import ProximityPrize.SubmissionBinaryLower.LocalBands73
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofG25663x100
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpd88ba0e9dcr0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpd88ba0e9dcr1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpd88ba0e9dcr2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpd88ba0e9dcr3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpd88ba0e9dcr4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpd88ba0e9dcr5:FQ.R:=.le (.v 1) (.k 513)
private noncomputable def lpd88ba0e9dcr6:FQ.R:=.le (.mul (4) (.add (.k 128) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpd88ba0e9dcr7:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpd88ba0e9dcr8:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpd88ba0e9dcr9:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lpd88ba0e9dcr10:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr11:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr12:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpd88ba0e9dcr13:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpd88ba0e9dcr14:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpd88ba0e9dcr15:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpd88ba0e9dcr16:FQ.R:=.le (.mul (4) (.add (.k 215) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpd88ba0e9dcr17:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpd88ba0e9dcr18:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpd88ba0e9dcr19:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpd88ba0e9dcr20:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lpd88ba0e9dcr21:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr22:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpd88ba0e9dcr23:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpd88ba0e9dcr24:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpd88ba0e9dcr25:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpd88ba0e9dcr26:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpd88ba0e9dcr27:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpd88ba0e9dcr28:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpd88ba0e9dcr29:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr30:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lpd88ba0e9dcr31:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 4)
private noncomputable def lpd88ba0e9dcr32:FQ.R:=.le (.v 3) (.k 172)
private noncomputable def lpd88ba0e9dcr33:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpd88ba0e9dcr34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpd88ba0e9dcr35:FQ.R:=.le (.neg (.v 2)) (.v 3)
private noncomputable def lpd88ba0e9dcr36:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 255))
private noncomputable def lpd88ba0e9dcr37:FQ.R:=.le (.add (.neg (.k 2566)) (.k 1)) (.v 5)
private noncomputable def lpd88ba0e9dcr38:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (256) (.neg (.k 49)))
private noncomputable def lpd88ba0e9dcr39:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpd88ba0e9dcr40:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpd88ba0e9dcr41:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr42:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpd88ba0e9dcr43:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpd88ba0e9dcr44:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpd88ba0e9dcr45:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpd88ba0e9dcr46:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpd88ba0e9dcr47:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpd88ba0e9dcr48:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpd88ba0e9dcr49:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpd88ba0e9dcr50:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpd88ba0e9dcr51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpd88ba0e9dcr52:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr53:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpd88ba0e9dcr54:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpd88ba0e9dcr55:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpd88ba0e9dcr56:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpd88ba0e9dcr57:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpd88ba0e9dcr58:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lpd88ba0e9dcr59:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lpd88ba0e9dcr60:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lpd88ba0e9dcr61:FQ.R:=.le (.v 6) (.k 10189)
private noncomputable def lpd88ba0e9dcr62:FQ.R:=.le (.v 4) (.neg (.k 2566))
private noncomputable def lpd88ba0e9dcr63:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpd88ba0e9dcr64:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpd88ba0e9dcr65:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lpd88ba0e9dcr66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr67:FQ.R:=.le (.sub (.v 0) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr68:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 0)
private noncomputable def lpd88ba0e9dcr69:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpd88ba0e9dcr70:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpd88ba0e9dcr71:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpd88ba0e9dcr72:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpd88ba0e9dcr73:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpd88ba0e9dcr74:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpd88ba0e9dcr75:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpd88ba0e9dcr76:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpd88ba0e9dcr77:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpd88ba0e9dcr78:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpd88ba0e9dcr79:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lpd88ba0e9dcr80:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpd88ba0e9dcr81:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpd88ba0e9dcr82:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpd88ba0e9dcr83:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr84:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpd88ba0e9dcr85:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpd88ba0e9dcr86:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd88ba0e9dcr87:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpd88ba0e9dcr88:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpd88ba0e9dcr89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpd88ba0e9dcr90:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpd88ba0e9dcr91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr92:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpd88ba0e9dcr93:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd88ba0e9dcr94:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpd88ba0e9dcr95:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpd88ba0e9dcr96:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpd88ba0e9dcr97:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpd88ba0e9dcr98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpd88ba0e9dcr99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lpd88ba0e9dcr100:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lpd88ba0e9dcr101:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpd88ba0e9dcr102:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpd88ba0e9dcr103:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpd88ba0e9dcr104:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpd88ba0e9dcr105:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr106:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr107:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lpd88ba0e9dcr108:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpd88ba0e9dcr109:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpd88ba0e9dcr110:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpd88ba0e9dcr111:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpd88ba0e9dcr112:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpd88ba0e9dcr113:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpd88ba0e9dcr114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr115:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpd88ba0e9dcr116:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpd88ba0e9dcr117:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpd88ba0e9dcr118:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lpd88ba0e9dcr119:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr120:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpd88ba0e9dcr121:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpd88ba0e9dcr122:FQ.R:=.le (.v 4) (.add (.v 3) (.v 2))
private noncomputable def lpd88ba0e9dcr123:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 2)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 8))) (.mul (4) (.v 4))))
private noncomputable def lpd88ba0e9dcr124:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lpd88ba0e9dcr125:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 255))
private noncomputable def lpd88ba0e9dcr126:FQ.R:=.le (.v 5) (.neg (.k 2566))
private noncomputable def lpd88ba0e9dcr127:FQ.R:=.le (.v 7) (.k 10193)
private noncomputable def lpd88ba0e9dcr128:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpd88ba0e9dcr129:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpd88ba0e9dcr130:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpd88ba0e9dcr131:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpd88ba0e9dcr132:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr133:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpd88ba0e9dcr134:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpd88ba0e9dcr135:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpd88ba0e9dcr136:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpd88ba0e9dcr137:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr138:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpd88ba0e9dcr139:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpd88ba0e9dcr140:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def lpd88ba0e9dcr141:FQ.R:=.le (.add (.v 0) (.v 3)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 5)) (.v 6)) (.mul (3) (.v 7))) (.mul (4) (.v 1))) (.v 3)) (.v 2)) (.v 7))
private noncomputable def lpd88ba0e9dcr142:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 8))
private noncomputable def lpd88ba0e9dcr143:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 256))
private noncomputable def lpd88ba0e9dcr144:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 89))
private noncomputable def lpd88ba0e9dcr145:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpd88ba0e9dcr146:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpd88ba0e9dcr147:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpd88ba0e9dcr148:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpd88ba0e9dcr149:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr150:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpd88ba0e9dcr151:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpd88ba0e9dcr152:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpd88ba0e9dcr153:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpd88ba0e9dcr154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr155:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpd88ba0e9dcr156:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpd88ba0e9dcr157:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpd88ba0e9dcr158:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (4) (.v 8))) (.mul (10) (.v 2))) (.mul (48) (.v 1))) (.k 28)) (.v 9)
private noncomputable def lpd88ba0e9dcr159:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 2))) (.mul (4) (.k 86))
private noncomputable def lpd88ba0e9dcr160:FQ.R:=.le (.v 9) (.k 322)
private noncomputable def lpd88ba0e9dcr161:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 7)
private noncomputable def lpd88ba0e9dcr162:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lpd88ba0e9dcr163:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def lpd88ba0e9dcr164:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr165:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lpd88ba0e9dcr166:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr167:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def lpd88ba0e9dcr168:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lpd88ba0e9dcr169:FQ.R:=.le (.v 7) (.k 355)
private noncomputable def lpd88ba0e9dcr170:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 6)
private noncomputable def lpd88ba0e9dcr171:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpd88ba0e9dcr172:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpd88ba0e9dcr173:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpd88ba0e9dcr174:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpd88ba0e9dcr175:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr176:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpd88ba0e9dcr177:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr178:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpd88ba0e9dcr179:FQ.R:=.le (.v 9) (.k 355)
private noncomputable def lpd88ba0e9dcr180:FQ.R:=.le (.v 10) (.k 271)
private noncomputable def lpd88ba0e9dcr181:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lpd88ba0e9dcr182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 4))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr183:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 3))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpd88ba0e9dcr184:FQ.R:=.le (.sub (.v 7) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr185:FQ.R:=.le (.v 10) (.k 286)
private noncomputable def lpd88ba0e9dcr186:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 8)
private noncomputable def lpd88ba0e9dcr187:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpd88ba0e9dcr188:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpd88ba0e9dcr189:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpd88ba0e9dcr190:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28115209978) (.sub (.v 0) (.v 1))) (.mul (26841331826) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5148042627) (.v 3))) (.mul (19327786522) (.sub (.v 4) (.v 5)))) (.mul (-24475813149) (.v 6))) (.mul (-4328251586) (.sub (.v 7) (.v 5)))) (.mul (710338232) (.v 8))) (.mul (545394527) (.v 9))) (.mul (802532916) (.v 10))) (.mul (100) (.v 11))) (.mul (1000167895) (.v 12))) (.mul (472781020) (.v 13))) (.mul (343692553) (.v 14))) (.k 0)
private noncomputable def lpd88ba0e9dcr191:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpd88ba0e9dcr192:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lpd88ba0e9dcr193:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpd88ba0e9dcr194:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpd88ba0e9dcr195:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpd88ba0e9dcr196:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpd88ba0e9dcr197:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpd88ba0e9dcr198:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd88ba0e9dcr199:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpd88ba0e9dcr200:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpd88ba0e9dcr201:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpd88ba0e9dcr202:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpd88ba0e9dcr203:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpd88ba0e9dcr204:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpd88ba0e9dcr205:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpd88ba0e9dcr206:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr207:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpd88ba0e9dcr208:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpd88ba0e9dcr209:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpd88ba0e9dcr210:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpd88ba0e9dcr211:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpd88ba0e9dcr212:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpd88ba0e9dcr213:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpd88ba0e9dcr214:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpd88ba0e9dcr215:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lpd88ba0e9dcr216:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr217:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lpd88ba0e9dcr218:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpd88ba0e9dcr219:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpd88ba0e9dcr220:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpd88ba0e9dcr221:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpd88ba0e9dcr222:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpd88ba0e9dcr223:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr224:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd88ba0e9dcr225:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr226:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 128))
private noncomputable def lpd88ba0e9dcr227:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpd88ba0e9dcr228:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpd88ba0e9dcr229:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 10)
private noncomputable def lpd88ba0e9dcr230:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpd88ba0e9dcr231:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpd88ba0e9dcr232:FQ.R:=.le (.mul (4) (.add (.k 128) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd88ba0e9dcr233:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpd88ba0e9dcr234:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lpd88ba0e9dcr235:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpd88ba0e9dcr236:FQ.R:=.le (.v 9) (.k 440)
private noncomputable def lpd88ba0e9dcr237:FQ.R:=.le (.add (.k 440) (.k 1)) (.v 9)
private noncomputable def lpd88ba0e9dcr238:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpd88ba0e9dcr239:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd88ba0e9dcr240:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpd88ba0e9dcr241:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpd88ba0e9dcr242:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpd88ba0e9dcr243:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpd88ba0e9dcr244:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpd88ba0e9dcr245:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpd88ba0e9dcr246:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpd88ba0e9dcr247:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr248:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpd88ba0e9dcr249:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd88ba0e9dcr250:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpd88ba0e9dcr251:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd88ba0e9dcr252:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpd88ba0e9dcr253:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd88ba0e9dcr254:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd88ba0e9dcr255:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd88ba0e9dcr256:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpd88ba0e9dcr257:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpd88ba0e9dcr258:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr259:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpd88ba0e9dcr260:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpd88ba0e9dcr261:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpd88ba0e9dcr262:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpd88ba0e9dcr263:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lpd88ba0e9dcr264:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr265:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr266:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr267:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr268:FQ.R:=.le (.mul (-8) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr269:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr270:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr271:FQ.R:=.le (.mul (-12) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr272:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28115209978) (.sub (.v 0) (.v 1))) (.mul (26841331826) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5148042627) (.v 3))) (.mul (19327786522) (.sub (.v 4) (.v 5)))) (.mul (-24475813149) (.v 6))) (.mul (-4328251586) (.sub (.v 7) (.v 5)))) (.mul (710338232) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (545394527) (.v 9))) (.mul (802532916) (.v 10))) (.mul (-10317850084) (.v 11))) (.mul (100) (.v 12))) (.mul (1000167895) (.v 13))) (.mul (472781020) (.v 14))) (.mul (343692553) (.v 15))) (.k 0)
private noncomputable def lpd88ba0e9dcr273:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr274:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpd88ba0e9dcr275:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpd88ba0e9dcr276:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lpd88ba0e9dcr277:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpd88ba0e9dcr278:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpd88ba0e9dcr279:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpd88ba0e9dcr280:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 255))
private noncomputable def lpd88ba0e9dcr281:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (256) (.neg (.k 49)))
private noncomputable def lpd88ba0e9dcr282:FQ.R:=.le (.v 7) (.neg (.k 2566))
private noncomputable def lpd88ba0e9dcr283:FQ.R:=.le (.mul (256) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr284:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpd88ba0e9dcr285:FQ.R:=.le (.add (.k 10189) (.k 1)) (.v 9)
private noncomputable def lpd88ba0e9dcr286:FQ.R:=.le (.mul (2) (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd88ba0e9dcr287:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpd88ba0e9dcr288:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpd88ba0e9dcr289:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpd88ba0e9dcr290:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr291:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lpd88ba0e9dcr292:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpd88ba0e9dcr293:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpd88ba0e9dcr294:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr295:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpd88ba0e9dcr296:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpd88ba0e9dcr297:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpd88ba0e9dcr298:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpd88ba0e9dcr299:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpd88ba0e9dcr300:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr301:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 256))) (.v 14)
private noncomputable def lpd88ba0e9dcr302:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpd88ba0e9dcr303:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpd88ba0e9dcr304:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr305:FQ.R:=.le (.mul (9) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr306:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lpd88ba0e9dcr307:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr308:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lpd88ba0e9dcr309:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd88ba0e9dcr310:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpd88ba0e9dcr311:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lpd88ba0e9dcr312:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd88ba0e9dcr313:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd88ba0e9dcr314:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpd88ba0e9dcr315:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpd88ba0e9dcr316:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr317:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpd88ba0e9dcr318:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpd88ba0e9dcr319:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpd88ba0e9dcr320:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpd88ba0e9dcr321:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpd88ba0e9dcr322:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpd88ba0e9dcr323:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr324:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr325:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr326:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr327:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpd88ba0e9dcr328:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpd88ba0e9dcr329:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr330:FQ.R:=.le (.mul (2) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr331:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr332:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpd88ba0e9dcr333:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpd88ba0e9dcr334:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpd88ba0e9dcr335:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpd88ba0e9dcr336:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr337:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpd88ba0e9dcr338:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpd88ba0e9dcr339:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpd88ba0e9dcr340:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpd88ba0e9dcr341:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpd88ba0e9dcr342:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpd88ba0e9dcr343:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lpd88ba0e9dcr344:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lpd88ba0e9dcr345:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpd88ba0e9dcr346:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpd88ba0e9dcr347:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpd88ba0e9dcr348:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpd88ba0e9dcr349:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpd88ba0e9dcr350:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpd88ba0e9dcr351:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpd88ba0e9dcr352:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lpd88ba0e9dcr353:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpd88ba0e9dcr354:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 86))
private noncomputable def lpd88ba0e9dcr355:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpd88ba0e9dcr356:FQ.R:=.le (.add (.k 322) (.k 1)) (.v 9)
private noncomputable def lpd88ba0e9dcr357:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpd88ba0e9dcr358:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpd88ba0e9dcr359:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lpd88ba0e9dcr360:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def lpd88ba0e9dcr361:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpd88ba0e9dcr362:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpd88ba0e9dcr363:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpd88ba0e9dcr364:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpd88ba0e9dcr365:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def lpd88ba0e9dcr366:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpd88ba0e9dcr367:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpd88ba0e9dcr368:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpd88ba0e9dcr369:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpd88ba0e9dcr370:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpd88ba0e9dcr371:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpd88ba0e9dcr372:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr373:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpd88ba0e9dcr374:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpd88ba0e9dcr375:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpd88ba0e9dcr376:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpd88ba0e9dcr377:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpd88ba0e9dcr378:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def lpd88ba0e9dcr379:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 215))
private noncomputable def lpd88ba0e9dcr380:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def lpd88ba0e9dcr381:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 256))
private noncomputable def lpd88ba0e9dcr382:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def lpd88ba0e9dcr383:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr384:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lpd88ba0e9dcr385:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lpd88ba0e9dcr386:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr387:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpd88ba0e9dcr388:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpd88ba0e9dcr389:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpd88ba0e9dcr390:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpd88ba0e9dcr391:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lpd88ba0e9dcr392:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lpd88ba0e9dcr393:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lpd88ba0e9dcr394:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr395:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpd88ba0e9dcr396:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpd88ba0e9dcr397:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lpd88ba0e9dcr398:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lpd88ba0e9dcr399:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lpd88ba0e9dcr400:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lpd88ba0e9dcr401:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lpd88ba0e9dcr402:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lpd88ba0e9dcr403:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lpd88ba0e9dcr404:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpd88ba0e9dcr405:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lpd88ba0e9dcr406:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lpd88ba0e9dcr407:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpd88ba0e9dcr408:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def lpd88ba0e9dcc0:List FQ.C:=[⟨[lpd88ba0e9dcr0,lpd88ba0e9dcr1],[1,1]⟩,⟨[lpd88ba0e9dcr1,lpd88ba0e9dcr0],[1,1]⟩,⟨[lpd88ba0e9dcr2,lpd88ba0e9dcr3],[1,1]⟩]
private theorem lpd88ba0e9dck0:FQ.allOk 1 lpd88ba0e9dcc0=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc1:List FQ.C:=[⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr5,lpd88ba0e9dcr6],[2,1,1]⟩,⟨[lpd88ba0e9dcr7,lpd88ba0e9dcr8,lpd88ba0e9dcr9],[4,1,1]⟩,⟨[lpd88ba0e9dcr7,lpd88ba0e9dcr8,lpd88ba0e9dcr10],[4,1,1]⟩,⟨[lpd88ba0e9dcr7,lpd88ba0e9dcr8,lpd88ba0e9dcr11],[4,1,1]⟩,⟨[lpd88ba0e9dcr1,lpd88ba0e9dcr12,lpd88ba0e9dcr13],[2,1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr14,lpd88ba0e9dcr15],[2,1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr16,lpd88ba0e9dcr15],[2,1,1]⟩]
private theorem lpd88ba0e9dck1:FQ.allOk 2 lpd88ba0e9dcc1=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc2:List FQ.C:=[⟨[lpd88ba0e9dcr17,lpd88ba0e9dcr18],[1,1]⟩,⟨[lpd88ba0e9dcr19,lpd88ba0e9dcr20],[1,1]⟩,⟨[lpd88ba0e9dcr21,lpd88ba0e9dcr22],[1,1]⟩,⟨[lpd88ba0e9dcr22,lpd88ba0e9dcr21],[1,1]⟩]
private theorem lpd88ba0e9dck2:FQ.allOk 3 lpd88ba0e9dcc2=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc3:List FQ.C:=[⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr24,lpd88ba0e9dcr25,lpd88ba0e9dcr26,lpd88ba0e9dcr27],[3,2,1,1,2]⟩]
private theorem lpd88ba0e9dck3:FQ.allOk 4 lpd88ba0e9dcc3=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc4:List FQ.C:=[⟨[lpd88ba0e9dcr7,lpd88ba0e9dcr28,lpd88ba0e9dcr29,lpd88ba0e9dcr30,lpd88ba0e9dcr31,lpd88ba0e9dcr32],[8,-4,1,4,4,8]⟩]
private theorem lpd88ba0e9dck4:FQ.allOk 5 lpd88ba0e9dcc4=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc5:List FQ.C:=[⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr35,lpd88ba0e9dcr36,lpd88ba0e9dcr37,lpd88ba0e9dcr38],[4,4,4,4,4,4,1]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr39,lpd88ba0e9dcr40,lpd88ba0e9dcr41,lpd88ba0e9dcr42,lpd88ba0e9dcr43,lpd88ba0e9dcr44],[10,12,-6,1,-6,2,10]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr46,lpd88ba0e9dcr47,lpd88ba0e9dcr48,lpd88ba0e9dcr49,lpd88ba0e9dcr50],[3,2,3,4,1,1,6]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr47,lpd88ba0e9dcr51,lpd88ba0e9dcr52,lpd88ba0e9dcr53],[5,3,3,4,1,6,3]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr54,lpd88ba0e9dcr55,lpd88ba0e9dcr56,lpd88ba0e9dcr57],[2,1,1,1,-3,1]⟩]
private theorem lpd88ba0e9dck5:FQ.allOk 6 lpd88ba0e9dcc5=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc6:List FQ.C:=[⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr46,lpd88ba0e9dcr58,lpd88ba0e9dcr59,lpd88ba0e9dcr60,lpd88ba0e9dcr61,lpd88ba0e9dcr62],[39,38,1,8,1,1,1,4]⟩,⟨[lpd88ba0e9dcr63,lpd88ba0e9dcr64,lpd88ba0e9dcr65,lpd88ba0e9dcr66,lpd88ba0e9dcr67,lpd88ba0e9dcr68,lpd88ba0e9dcr26,lpd88ba0e9dcr69],[4,12,8,-3,4,4,12,12]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr70,lpd88ba0e9dcr47,lpd88ba0e9dcr71,lpd88ba0e9dcr72,lpd88ba0e9dcr73,lpd88ba0e9dcr74,lpd88ba0e9dcr75],[3,3,4,3,1,2,3,8]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr46,lpd88ba0e9dcr47,lpd88ba0e9dcr76,lpd88ba0e9dcr77,lpd88ba0e9dcr78,lpd88ba0e9dcr79],[3,3,5,6,1,-1,1,9]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr80,lpd88ba0e9dcr47,lpd88ba0e9dcr81,lpd88ba0e9dcr82,lpd88ba0e9dcr83,lpd88ba0e9dcr84,lpd88ba0e9dcr57],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpd88ba0e9dck6:FQ.allOk 7 lpd88ba0e9dcc6=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc7:List FQ.C:=[⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr85,lpd88ba0e9dcr86,lpd88ba0e9dcr87,lpd88ba0e9dcr88,lpd88ba0e9dcr89,lpd88ba0e9dcr90],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr85,lpd88ba0e9dcr86,lpd88ba0e9dcr87,lpd88ba0e9dcr88,lpd88ba0e9dcr91,lpd88ba0e9dcr90],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr85,lpd88ba0e9dcr86,lpd88ba0e9dcr87,lpd88ba0e9dcr88,lpd88ba0e9dcr92,lpd88ba0e9dcr90],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr46,lpd88ba0e9dcr85,lpd88ba0e9dcr93,lpd88ba0e9dcr94,lpd88ba0e9dcr95,lpd88ba0e9dcr96,lpd88ba0e9dcr97],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr46,lpd88ba0e9dcr85,lpd88ba0e9dcr93,lpd88ba0e9dcr94,lpd88ba0e9dcr95,lpd88ba0e9dcr96,lpd88ba0e9dcr98],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr46,lpd88ba0e9dcr85,lpd88ba0e9dcr93,lpd88ba0e9dcr94,lpd88ba0e9dcr96,lpd88ba0e9dcr99,lpd88ba0e9dcr100],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lpd88ba0e9dcr101,lpd88ba0e9dcr102,lpd88ba0e9dcr103,lpd88ba0e9dcr104,lpd88ba0e9dcr105,lpd88ba0e9dcr106,lpd88ba0e9dcr107,lpd88ba0e9dcr108,lpd88ba0e9dcr109],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr45,lpd88ba0e9dcr110,lpd88ba0e9dcr111,lpd88ba0e9dcr112,lpd88ba0e9dcr113,lpd88ba0e9dcr114,lpd88ba0e9dcr115],[12,8,4,4,12,8,-3,12]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr116,lpd88ba0e9dcr117,lpd88ba0e9dcr118,lpd88ba0e9dcr119,lpd88ba0e9dcr120,lpd88ba0e9dcr121,lpd88ba0e9dcr69],[14,4,12,8,-3,6,6,12]⟩]
private theorem lpd88ba0e9dck7:FQ.allOk 8 lpd88ba0e9dcc7=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc8:List FQ.C:=[⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr35,lpd88ba0e9dcr122,lpd88ba0e9dcr123,lpd88ba0e9dcr124,lpd88ba0e9dcr125,lpd88ba0e9dcr126,lpd88ba0e9dcr127],[40,195,195,28,12,1,24,40,20,3]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr85,lpd88ba0e9dcr128,lpd88ba0e9dcr129,lpd88ba0e9dcr130,lpd88ba0e9dcr131,lpd88ba0e9dcr132,lpd88ba0e9dcr133],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr46,lpd88ba0e9dcr134,lpd88ba0e9dcr94,lpd88ba0e9dcr135,lpd88ba0e9dcr136,lpd88ba0e9dcr137,lpd88ba0e9dcr138,lpd88ba0e9dcr139],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr46,lpd88ba0e9dcr85,lpd88ba0e9dcr140,lpd88ba0e9dcr141,lpd88ba0e9dcr142,lpd88ba0e9dcr143,lpd88ba0e9dcr144,lpd88ba0e9dcr121],[8,8,4,4,12,2,-6,1,10,8]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr145,lpd88ba0e9dcr146,lpd88ba0e9dcr147,lpd88ba0e9dcr148,lpd88ba0e9dcr104,lpd88ba0e9dcr149,lpd88ba0e9dcr150,lpd88ba0e9dcr151,lpd88ba0e9dcr152],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr34,lpd88ba0e9dcr153,lpd88ba0e9dcr113,lpd88ba0e9dcr154,lpd88ba0e9dcr155,lpd88ba0e9dcr156,lpd88ba0e9dcr83,lpd88ba0e9dcr157],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpd88ba0e9dck8:FQ.allOk 9 lpd88ba0e9dcc8=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc9:List FQ.C:=[⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr46,lpd88ba0e9dcr153,lpd88ba0e9dcr113,lpd88ba0e9dcr154,lpd88ba0e9dcr158,lpd88ba0e9dcr83,lpd88ba0e9dcr159,lpd88ba0e9dcr160,lpd88ba0e9dcr161],[20,192,8,20,40,15,4,40,16,4,220]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr33,lpd88ba0e9dcr162,lpd88ba0e9dcr163,lpd88ba0e9dcr164,lpd88ba0e9dcr165,lpd88ba0e9dcr166,lpd88ba0e9dcr167,lpd88ba0e9dcr168,lpd88ba0e9dcr169,lpd88ba0e9dcr170],[20,40,20,40,15,4,40,4,192,16,220]⟩]
private theorem lpd88ba0e9dck9:FQ.allOk 10 lpd88ba0e9dcc9=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc10:List FQ.C:=[⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr171,lpd88ba0e9dcr172,lpd88ba0e9dcr173,lpd88ba0e9dcr174,lpd88ba0e9dcr175,lpd88ba0e9dcr176,lpd88ba0e9dcr177,lpd88ba0e9dcr178,lpd88ba0e9dcr179,lpd88ba0e9dcr180],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[lpd88ba0e9dcr23,lpd88ba0e9dcr24,lpd88ba0e9dcr85,lpd88ba0e9dcr181,lpd88ba0e9dcr174,lpd88ba0e9dcr182,lpd88ba0e9dcr183,lpd88ba0e9dcr184,lpd88ba0e9dcr185,lpd88ba0e9dcr27,lpd88ba0e9dcr179,lpd88ba0e9dcr186],[20,192,40,20,40,15,4,40,4,192,16,220]⟩,⟨[lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr171,lpd88ba0e9dcr172,lpd88ba0e9dcr173,lpd88ba0e9dcr187,lpd88ba0e9dcr174,lpd88ba0e9dcr175,lpd88ba0e9dcr176,lpd88ba0e9dcr188,lpd88ba0e9dcr189,lpd88ba0e9dcr151],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpd88ba0e9dck10:FQ.allOk 11 lpd88ba0e9dcc10=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc11:List FQ.C:=[⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr192,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr198,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr201,lpd88ba0e9dcr202,lpd88ba0e9dcr203,lpd88ba0e9dcr204],[1,710338232,7889222964,3200,1273878152,100,545394527,802532916,5523726687,9475814649,5523723487,9476275013,-5148029827,1000167895,472781020,343692553]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr192,lpd88ba0e9dcr193,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr198,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr201,lpd88ba0e9dcr202,lpd88ba0e9dcr203,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[1,710338232,7889222964,3200,1273878152,545394527,802532916,5523726687,9475814649,5523723487,9476275013,-5148029827,1000167895,472781020,100,343692553]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr210,lpd88ba0e9dcr211,lpd88ba0e9dcr212,lpd88ba0e9dcr213,lpd88ba0e9dcr214,lpd88ba0e9dcr215,lpd88ba0e9dcr216],[2,1420676464,2000335790,53682631652,2547756304,200,1090789054,1605065832,8907022422,17881915786,48951626298,1070672640,29999069872,6827207141,945562040,687385106]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr210,lpd88ba0e9dcr211,lpd88ba0e9dcr212,lpd88ba0e9dcr213,lpd88ba0e9dcr214,lpd88ba0e9dcr215,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[2,1420676464,2000335790,53682631652,2547756304,1090789054,1605065832,8907022422,17881915786,48951626298,1070672640,29999069872,6827207141,945562040,200,687385106]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr210,lpd88ba0e9dcr211,lpd88ba0e9dcr212,lpd88ba0e9dcr213,lpd88ba0e9dcr215,lpd88ba0e9dcr217,lpd88ba0e9dcr218],[2,1420676464,2000335790,53682631652,2547756304,200,1090789054,1605065832,8907022422,17881915786,48951626298,1070672640,29999069872,945562040,6139822035,687385106]⟩]
private theorem lpd88ba0e9dck11:FQ.allOk 15 lpd88ba0e9dcc11=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc12:List FQ.C:=[⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr219,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr224,lpd88ba0e9dcr225,lpd88ba0e9dcr226],[4,2841352928,4000671580,18673853056,53990736112,13574998564,5095512608,400,24607360100,86995362056,10907890540,59988720196,-26963823707,1891124080,2181578108,1374770212,5516180768]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr224,lpd88ba0e9dcr225,lpd88ba0e9dcr229,lpd88ba0e9dcr226],[124,88081940768,124020818980,1485179771044,4990322066808,157960890848,12400,43281213156,1529902823832,2825258023572,165019754116,-489628829669,58624846480,24347708192,42617876572,723793447576,721670198760]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr230,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr231,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr225,lpd88ba0e9dcr232,lpd88ba0e9dcr121],[4,2841352928,4000671580,13050700328,19634266972,2181578108,5095512608,400,2181578108,29196330324,26788938208,39736405956,-9511198843,1891124080,1374770212,3210131664,24347708192]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr224,lpd88ba0e9dcr225,lpd88ba0e9dcr233,lpd88ba0e9dcr234,lpd88ba0e9dcr235,lpd88ba0e9dcr236],[4,2841352928,4000671580,212895304930,454287073512,5095512608,400,287143530756,23655026770,-52458096167,1891124080,4731005354,1374770212,12688086204,15713889752,44115865708,2549427246]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr224,lpd88ba0e9dcr225,lpd88ba0e9dcr233,lpd88ba0e9dcr235,lpd88ba0e9dcr237],[164,116495470048,164027534780,1551388357904,5866091535368,208916016928,16400,7856944876,5393045521684,172376192656,-555822133019,77536087280,32903849556,56365578692,2115171344192,2130885233944,48683907996]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr224,lpd88ba0e9dcr225,lpd88ba0e9dcr232,lpd88ba0e9dcr238],[124,88081940768,124020818980,1485179771044,4990322066808,157960890848,12400,43281213156,1529902823832,2825258023572,165019754116,-489628829669,58624846480,24347708192,42617876572,2123248816,1447586895152]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr225,lpd88ba0e9dcr239],[4,2841352928,4000671580,47095652784,28846045320,5095512608,400,2181578108,24347708192,26788938208,44585028088,2181578108,15135929844,-9511198843,1891124080,1374770212,3210131664]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr228,lpd88ba0e9dcr219,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr224,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[4,2841352928,4000671580,65023097648,23228314908,5095512608,1379045192,530812204,25455593088,67055949736,5391709772,24766324836,-15931462171,1891124080,802532916,400,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr241,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr242,lpd88ba0e9dcr224,lpd88ba0e9dcr225],[12,8524058784,12002014740,95011337314,443804106420,31504647996,20226024306,15286537824,1200,32723671620,28873708446,340914166956,-53310567281,5673372240,1379045192,2407598748,4124310636]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr241,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr242,lpd88ba0e9dcr224,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[12,8524058784,12002014740,95011337314,443804106420,31504647996,20226024306,15286537824,32723671620,28873708446,340914166956,-53310567281,5673372240,1379045192,2407598748,1200,4124310636]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr242,lpd88ba0e9dcr245,lpd88ba0e9dcr225],[3,2131014696,3000503685,9337244810,9557121117,3821634456,300,52971636354,2407598748,12274933188,32726453004,28636768998,-24603115805,1418343060,545394527,61152554259,1031077659]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr242,lpd88ba0e9dcr245,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[3,2131014696,3000503685,9337244810,9557121117,3821634456,52971636354,2407598748,12274933188,32726453004,28636768998,-24603115805,1418343060,545394527,61152554259,300,1031077659]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr247,lpd88ba0e9dcr225,lpd88ba0e9dcr248],[4,2841352928,4000671580,10903212766,1831229104,64889271104,38182358664,5095512608,400,29999069872,103352520092,-16055933167,1891124080,26788938208,1090789054,1374770212,10907890540]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr249],[4,2841352928,4000671580,69065381632,73965932540,16366577584,5095512608,400,10907890540,29999069872,9076661436,103352520092,-16055933167,1891124080,26788938208,1374770212,1090789054]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr250,lpd88ba0e9dcr251],[20,14206764640,20003357900,51795869760,118235370920,25477563040,2000,99922759880,31935619780,118059729580,207838175300,-80279665835,9455620400,15884961460,6873851060,2269165359,3184779911]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr225,lpd88ba0e9dcr253],[4,2841352928,4000671580,27265048576,30334370380,9076661436,21820522854,5095512608,400,29999069872,70628848472,-16055933167,1891124080,26788938208,16361835810,1374770212,1090789054]⟩]
private theorem lpd88ba0e9dck12:FQ.allOk 16 lpd88ba0e9dcc12=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc13:List FQ.C:=[⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr254],[12,8524058784,12002014740,25555767900,27229984308,109079097400,15286537824,1200,21815781080,5467978592,89997209616,179162873796,-48167799501,5673372240,80366814624,4124310636,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr255],[24,17048117568,24004029480,32695604976,138374660120,54459968616,229094151984,30573075648,2400,21815781080,179994419232,401957309752,-96335599002,11346744480,160733629248,8248621272,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr247,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[4,2841352928,4000671580,10903212766,73965932540,9076661436,16366577584,5095512608,10907890540,29999069872,103352520092,-16055933167,1891124080,26788938208,1090789054,400,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr256,lpd88ba0e9dcr248],[4,2841352928,4000671580,27544084644,1831229104,38182358664,5095512608,400,29999069872,70907884540,32444635552,-16055933167,1891124080,26788938208,1374770212,1090789054,10907890540]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr249],[4,2841352928,4000671580,23005753926,9076661436,16366577584,5095512608,400,10907890540,29999069872,66369553822,36982966270,-16055933167,1891124080,26788938208,1374770212,1090789054]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr250,lpd88ba0e9dcr251],[20,14206764640,20003357900,144133305800,25477563040,2000,99922759880,57833554660,92161794700,207838175300,-80279665835,9455620400,41782896340,6873851060,25897934880,2269165359,3184779911]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr258,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr253],[20,14206764640,20003357900,222560882220,25477563040,2000,149995349360,299999970000,7760965180,-80279665835,9455620400,133944691040,13734218280,2269165359,6873851060,18931470635,3184779911]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr254],[12,8524058784,12002014740,25555767900,27229984308,114547075992,15286537824,1200,21815781080,89997209616,179162873796,-48167799501,5673372240,80366814624,4124310636,5467978592,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr259,lpd88ba0e9dcr248],[4,2841352928,4000671580,1831229104,59719103676,5095512608,400,29720033804,279036068,59720957932,-16055933167,1891124080,26509902140,1374770212,5179586976,1090789054,10907890540]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr250,lpd88ba0e9dcr251],[4,2841352928,4000671580,7372943576,39886076524,5095512608,400,12611608400,29999069872,56313522212,-16055933167,1891124080,26788938208,1374770212,8866058764,85185893,1005603161]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr258,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr253],[20,14206764640,20003357900,15521930360,222560882220,25477563040,2000,149995349360,307760935180,-80279665835,9455620400,133944691040,13734218280,2269165359,6873851060,11170505455,3184779911]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr241,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr258,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr260],[220,156274411040,220036936900,89556158000,2680431181460,280253193440,22000,1637392219900,8371082040,3295814128980,-883076324185,104011824400,1460834978380,29857180951,75612361660,432768008095,30136217019]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr258,lpd88ba0e9dcr225,lpd88ba0e9dcr257,lpd88ba0e9dcr261,lpd88ba0e9dcr248],[260,184687940320,260043652700,3481255858580,331208319520,26000,1823518132700,126421408980,3773578201020,-1043635655855,122923065200,1614859574540,2707101614,89360063780,177036737470,11365697816,535840961060]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr262],[24,17048117568,24004029480,32695604976,138374660120,54459968616,229094151984,30573075648,2400,21815781080,179994419232,401957309752,-96335599002,11346744480,160733629248,8248621272,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr263,lpd88ba0e9dcr256],[4,2841352928,4000671580,59988720196,1831229104,64889271104,16366577584,5095512608,400,29999069872,103352520092,-16055933167,1891124080,26788938208,1374770212,10907890540,1090789054]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr198,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr263,lpd88ba0e9dcr259],[4,2841352928,4000671580,32723735620,5095512608,400,3348357872,28804419252,1831229104,279036068,59720957932,-16055933167,1891124080,25594287588,1374770212,10907890540,1090789054]⟩]
private theorem lpd88ba0e9dck13:FQ.allOk 16 lpd88ba0e9dcc13=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc14:List FQ.C:=[⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr230,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr258,lpd88ba0e9dcr225,lpd88ba0e9dcr260],[20,14206764640,20003357900,68764932400,202806490340,6867109140,25477563040,2000,123373848340,26621501020,307760935180,-80279665835,9455620400,107323190020,2612520816,6873851060,2841424454]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr225,lpd88ba0e9dcr263,lpd88ba0e9dcr261],[12,8524058784,12002014740,100957792558,15286537824,1200,4630870388,83745898184,6251311432,173748670568,-48167799501,5673372240,74115503192,2707101614,4124310636,27229984308,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr225,lpd88ba0e9dcr263,lpd88ba0e9dcr262],[24,17048117568,24004029480,51417440,18626316432,212772058216,30573075648,2400,179994419232,369313122216,-96335599002,11346744480,160733629248,16322093768,8248621272,54459968616,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr258,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[4,2841352928,4000671580,16361771810,12739119644,32175083032,5095512608,32723671620,3210131664,59998139744,59998139744,16089395772,-16055933167,1891124080,1090789054,400,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr264,lpd88ba0e9dcr225],[4,2841352928,4000671580,30334370380,9076725436,5095512608,400,12743797418,29999069872,9076661436,70628848472,-16055933167,1891124080,26788938208,16361835810,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr264,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[4,2841352928,4000671580,30334370380,9076725436,5095512608,12743797418,29999069872,9076661436,70628848472,-16055933167,1891124080,26788938208,16361835810,1090789054,400,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr256,lpd88ba0e9dcr248],[4,2841352928,4000671580,59988720196,1831229104,64889271104,38182358664,5095512608,400,29999069872,103352520092,-16055933167,1891124080,26788938208,1374770212,1090789054,10907890540]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr265,lpd88ba0e9dcr225,lpd88ba0e9dcr253],[44,31254882208,44007387380,187054944602,235507059320,420005945304,56050638688,4400,329989768592,67119604176,744193661572,-176615264837,20802364880,294678320288,3272367162,15122472332,8726312432]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr254],[12,8524058784,12002014740,21762005716,25555767900,114547075992,15286537824,1200,21815781080,89997209616,27229984308,179162873796,-48167799501,5673372240,80366814624,4124310636,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr255],[24,17048117568,24004029480,87155573592,138374660120,229094151984,30573075648,2400,21815781080,179994419232,54459968616,401957309752,-96335599002,11346744480,160733629248,8248621272,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr259,lpd88ba0e9dcr248],[4,2841352928,4000671580,1831229104,10359173952,54539516700,5095512608,400,24540446828,5458623044,59720957932,-16055933167,1891124080,21330315164,1374770212,1090789054,10907890540]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr221,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr249],[4,2841352928,4000671580,32082415362,16366577584,5095512608,400,10907890540,29999069872,9076661436,66369553822,36982966270,-16055933167,1891124080,26788938208,1374770212,1090789054]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr250,lpd88ba0e9dcr251],[60,42620293920,60010073700,37327879700,590825571920,76432689120,6000,181708550060,449986048080,118059729580,859633985060,-240838997505,28366861200,401834073120,20621553180,904509598,15457326212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr265,lpd88ba0e9dcr225,lpd88ba0e9dcr253],[44,31254882208,44007387380,119935340426,235507059320,67119604176,420005945304,56050638688,4400,329989768592,744193661572,-176615264837,20802364880,294678320288,3272367162,15122472332,8726312432]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr265,lpd88ba0e9dcr225,lpd88ba0e9dcr260],[44,31254882208,44007387380,119935340426,235507059320,67119604176,420005945304,56050638688,4400,329989768592,744193661572,-176615264837,20802364880,294678320288,3272367162,15122472332,8726312432]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr265,lpd88ba0e9dcr225,lpd88ba0e9dcr261,lpd88ba0e9dcr248],[500,355169116000,500083947500,6466716376870,636939076000,50000,269654145230,3498436096380,251447637620,7248551612380,-2006991645875,236390510000,3097169638380,2707101614,171846276500,22273588356,1107511663360]⟩]
private theorem lpd88ba0e9dck14:FQ.allOk 16 lpd88ba0e9dcc14=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc15:List FQ.C:=[⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr254],[12,8524058784,12002014740,25555767900,21762005716,114547075992,15286537824,1200,21815781080,89997209616,5467978592,179162873796,-48167799501,5673372240,80366814624,4124310636,545394527]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr242,lpd88ba0e9dcr265,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[300,213101469600,300050368500,831803557235,2790288739470,382163445600,4685638092810,240759874800,1227493318800,3272645300400,2863676899800,-1135339571555,141834306000,13771083194,61152554259,30000,103107765900]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr251],[4,2841352928,4000671580,3618038392,8518589300,38182358664,5095512608,400,10907890540,29999069872,9076661436,59720957932,-16055933167,1891124080,26788938208,1374770212,1090789054]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr266,lpd88ba0e9dcr225,lpd88ba0e9dcr253],[20,14206764640,20003357900,108080288915,151671851900,190911793320,25477563040,2000,149995349360,45383307180,353144242360,-80279665835,9455620400,133944691040,1636183581,6873851060,3817761689]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr225,lpd88ba0e9dcr251],[4,2841352928,4000671580,8518589300,3618038392,38182358664,5095512608,400,10907890540,29999069872,5458623044,59720957932,-16055933167,1891124080,26788938208,1374770212,1090789054]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr266,lpd88ba0e9dcr225,lpd88ba0e9dcr253],[20,14206764640,20003357900,62696981735,151671851900,45383307180,190911793320,25477563040,2000,149995349360,353144242360,-80279665835,9455620400,133944691040,1636183581,6873851060,3817761689]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr266,lpd88ba0e9dcr225,lpd88ba0e9dcr260],[20,14206764640,20003357900,62696981735,151671851900,45383307180,190911793320,25477563040,2000,149995349360,353144242360,-80279665835,9455620400,133944691040,1636183581,6873851060,3817761689]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr246,lpd88ba0e9dcr266,lpd88ba0e9dcr225,lpd88ba0e9dcr261,lpd88ba0e9dcr248],[380,269928528160,380063800100,4939609781270,484073697760,38000,223345441350,2660977114540,188934523300,5511064906700,-1525313650865,179656787600,2356014606460,2707101614,130603170140,16819643086,862282836420]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr222,lpd88ba0e9dcr223,lpd88ba0e9dcr242,lpd88ba0e9dcr266,lpd88ba0e9dcr205,lpd88ba0e9dcr206],[240,170481175680,240040294800,645058661035,1987620774540,305730756480,4237730908320,192607899840,981994655040,2618116240320,2290941519840,-949040026750,113467444800,2863192654,61152554259,24000,82486212720]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr219,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr221,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr224,lpd88ba0e9dcr269],[4,2841352928,4000671580,65023097648,23228314908,5095512608,400,1379045192,530812204,25455593088,67055949736,5391709772,24766324836,-15931462171,1891124080,802532916,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr241,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr242,lpd88ba0e9dcr224,lpd88ba0e9dcr269],[12,8524058784,12002014740,95011337314,443804106420,31504647996,20226024306,15286537824,1200,32723671620,28873708446,340914166956,-53310567281,5673372240,1379045192,2407598748,4124310636]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr242,lpd88ba0e9dcr245,lpd88ba0e9dcr269],[3,2131014696,3000503685,9337244810,9557121117,3821634456,300,52971636354,2407598748,12274933188,32726453004,28636768998,-24603115805,1418343060,545394527,61152554259,1031077659]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr246,lpd88ba0e9dcr247,lpd88ba0e9dcr269],[4,2841352928,4000671580,10903212766,73965932540,9076661436,16366577584,5095512608,400,10907890540,29999069872,103352520092,-16055933167,1891124080,26788938208,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr258,lpd88ba0e9dcr269],[4,2841352928,4000671580,16361771810,12739119644,32175083032,5095512608,400,32723671620,3210131664,59998139744,59998139744,16089395772,-16055933167,1891124080,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr264,lpd88ba0e9dcr269],[4,2841352928,4000671580,55821965216,9076725436,5095512608,400,17255272454,9076661436,12743797418,70628848472,-16055933167,1891124080,14045140790,16361835810,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr242,lpd88ba0e9dcr265,lpd88ba0e9dcr269],[300,213101469600,300050368500,831803557235,2790288739470,382163445600,30000,4685638092810,240759874800,1227493318800,3272645300400,2863676899800,-1135339571555,141834306000,13771083194,61152554259,103107765900]⟩]
private theorem lpd88ba0e9dck15:FQ.allOk 16 lpd88ba0e9dcc15=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc16:List FQ.C:=[⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr267,lpd88ba0e9dcr268,lpd88ba0e9dcr242,lpd88ba0e9dcr266,lpd88ba0e9dcr269],[240,170481175680,240040294800,645058661035,1987620774540,305730756480,24000,4237730908320,192607899840,981994655040,2618116240320,2290941519840,-949040026750,113467444800,2863192654,61152554259,82486212720]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr228,lpd88ba0e9dcr219,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr220,lpd88ba0e9dcr221,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr224,lpd88ba0e9dcr269],[4,2841352928,4000671580,65023097648,23228314908,5095512608,400,1379045192,530812204,25455593088,67055949736,5391709772,24766324836,15931462171,1891124080,802532916,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr241,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr242,lpd88ba0e9dcr224,lpd88ba0e9dcr269],[12,8524058784,12002014740,95011337314,443804106420,31504647996,20226024306,15286537824,1200,32723671620,28873708446,340914166956,53310567281,5673372240,1379045192,2407598748,4124310636]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr242,lpd88ba0e9dcr245,lpd88ba0e9dcr269],[3,2131014696,3000503685,9337244810,9557121117,3821634456,300,52971636354,2407598748,12274933188,32726453004,28636768998,24603115805,1418343060,545394527,61152554259,1031077659]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr208,lpd88ba0e9dcr200,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr246,lpd88ba0e9dcr247,lpd88ba0e9dcr269],[4,2841352928,4000671580,10903212766,73965932540,9076661436,16366577584,5095512608,400,10907890540,29999069872,103352520092,16055933167,1891124080,26788938208,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr199,lpd88ba0e9dcr200,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr258,lpd88ba0e9dcr269],[4,2841352928,4000671580,16361771810,12739119644,32175083032,5095512608,400,32723671620,3210131664,59998139744,59998139744,16089395772,16055933167,1891124080,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr46,lpd88ba0e9dcr128,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr231,lpd88ba0e9dcr208,lpd88ba0e9dcr211,lpd88ba0e9dcr200,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr246,lpd88ba0e9dcr252,lpd88ba0e9dcr264,lpd88ba0e9dcr269],[4,2841352928,4000671580,30334370380,9076725436,5095512608,400,12743797418,29999069872,9076661436,70628848472,16055933167,1891124080,26788938208,16361835810,1090789054,1374770212]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr242,lpd88ba0e9dcr265,lpd88ba0e9dcr269],[300,213101469600,300050368500,831803557235,2790288739470,382163445600,30000,4685638092810,240759874800,1227493318800,3272645300400,2863676899800,1135339571555,141834306000,13771083194,61152554259,103107765900]⟩,⟨[lpd88ba0e9dcr190,lpd88ba0e9dcr191,lpd88ba0e9dcr207,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr194,lpd88ba0e9dcr244,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr211,lpd88ba0e9dcr199,lpd88ba0e9dcr270,lpd88ba0e9dcr271,lpd88ba0e9dcr242,lpd88ba0e9dcr266,lpd88ba0e9dcr269],[240,170481175680,240040294800,645058661035,1987620774540,305730756480,24000,4237730908320,192607899840,981994655040,2618116240320,2290941519840,949040026750,113467444800,2863192654,61152554259,82486212720]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr276,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr280,lpd88ba0e9dcr281],[6,6001007370,8024456414,188024438414,122305108518,7643268912,600,51543339132,4262029392,57744963852,1090789054,2836686120,57695017482,2062155318,72907078932,33145151106,1374108971]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr276,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr280,lpd88ba0e9dcr282,lpd88ba0e9dcr283],[12,12002014740,16048912828,376048876828,15286537824,1200,103086678264,8524058784,604710361776,2181578108,5673372240,360000252000,4124310636,145814157864,66290302212,244610217036,58404336317]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr243,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr280,lpd88ba0e9dcr285,lpd88ba0e9dcr283],[2,2000335790,113682609652,18952588426,2547756304,200,14999534936,1420676464,170245114748,59999994000,945562040,94730069226,687385106,13394469104,64730999354,1090789054,1359945433]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr284,lpd88ba0e9dcr276,lpd88ba0e9dcr277,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr286,lpd88ba0e9dcr287,lpd88ba0e9dcr281],[6,4262029392,6001007370,72634403450,122305108518,7643268912,600,26708058598,49670561068,57695017482,1090789054,2836686120,2062155318,48071798398,24549866376,61907100504,1374108971]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr278,lpd88ba0e9dcr291],[12,12002014740,72057695308,22618639028,37905176852,1200,6544734324,18644674868,9630394992,142088954380,8524058784,320509049944,66290302212,3508460545,5673372240,217899596084,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr284,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr278,lpd88ba0e9dcr292,lpd88ba0e9dcr293,lpd88ba0e9dcr291],[12,12002014740,72057695308,22618639028,37905176852,1200,6544734324,18644674868,9630394992,142088954380,66290302212,3508460545,5673372240,217899596084,320509049944,-8524058784,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr284,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr278,lpd88ba0e9dcr294,lpd88ba0e9dcr295,lpd88ba0e9dcr291],[12,12002014740,72057695308,22618639028,37905176852,1200,6544734324,18644674868,9630394992,142088954380,66290302212,3508460545,5673372240,217899596084,-317667697016,2841352928,4124310636]⟩]
private theorem lpd88ba0e9dck16:FQ.allOk 16 lpd88ba0e9dcc16=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc17:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr284,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr278,lpd88ba0e9dcr296,lpd88ba0e9dcr297,lpd88ba0e9dcr291],[12,12002014740,72057695308,22618639028,37905176852,1200,6544734324,18644674868,9630394992,142088954380,66290302212,3508460545,5673372240,217899596084,311984991160,8524058784,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr298,lpd88ba0e9dcr299,lpd88ba0e9dcr300,lpd88ba0e9dcr301,lpd88ba0e9dcr203,lpd88ba0e9dcr291],[8,6112253770,206145195584,8761563210,800,4363156216,6420263328,107155752832,5682705856,62088773098,57033869464,18952588426,138948867914,12166535521,3782248160,8001343160,2749540424]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr208,lpd88ba0e9dcr210,lpd88ba0e9dcr219,lpd88ba0e9dcr302,lpd88ba0e9dcr303,lpd88ba0e9dcr287,lpd88ba0e9dcr304,lpd88ba0e9dcr305,lpd88ba0e9dcr306],[6,4262029392,33145151106,78223497546,7643268912,600,3272367162,1227448701,3587748795,30888255762,25966728132,8656503172,72686984656,61907100504,6001007370,2836686120,2062155318]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr287,lpd88ba0e9dcr307,lpd88ba0e9dcr269,lpd88ba0e9dcr308,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr309],[12,8524058784,12002014740,284189898296,223666989180,22618639028,37905176852,1200,6544734324,9630394992,123814201008,3508460545,5673372240,4124310636,208379256592,179994419232,217899596084]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr284,lpd88ba0e9dcr287,lpd88ba0e9dcr310,lpd88ba0e9dcr206,lpd88ba0e9dcr311,lpd88ba0e9dcr312,lpd88ba0e9dcr235,lpd88ba0e9dcr313],[12,8524058784,12002014740,75810641704,432046245772,22618639028,37905176852,1200,6544734324,208379256592,123814201008,3508460545,5673372240,4124310636,217899596084,160733629248,9630394992]⟩]
private theorem lpd88ba0e9dck17:FQ.allOk 16 lpd88ba0e9dcc17=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc18:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr243,lpd88ba0e9dcr240,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr280,lpd88ba0e9dcr283],[2,2000335790,8960264438,58909204946,32042057074,2547756304,200,1090789054,13363351355,1090789054,1420676464,74255677996,945562040,46735350850,687385106,11758285523,21099437194,269156379]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr277,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr286,lpd88ba0e9dcr287,lpd88ba0e9dcr283],[2,1420676464,2000335790,25601232316,32042057074,2547756304,200,1090789054,2796292088,21134118534,1090789054,37775086412,945562040,687385106,1191226256,25635913656,20635700168,269156379]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr276,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr316,lpd88ba0e9dcr293],[4,4000671580,62376601531,70543867244,5095512608,400,1374108971,13163644128,32778401123,1374108971,23470876375,269156379,1891124080,38352321120,1374770212,16413265560,-38274594832,-2841352928]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr276,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr294,lpd88ba0e9dcr295],[12,12002014740,187129804593,211631601732,15286537824,1200,4122326913,39490932384,98335203369,4122326913,70412629125,807469137,5673372240,115056963360,4124310636,49239796680,-111982431568,2841352928]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr276,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr246,lpd88ba0e9dcr296,lpd88ba0e9dcr297],[4,4000671580,62376601531,70543867244,5095512608,400,1374108971,13163644128,32778401123,1374108971,23470876375,269156379,1891124080,38352321120,1374770212,16413265560,35433241904,2841352928]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr317,lpd88ba0e9dcr274,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr314,lpd88ba0e9dcr210,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr277,lpd88ba0e9dcr278,lpd88ba0e9dcr279,lpd88ba0e9dcr109,lpd88ba0e9dcr318],[2,2000335790,22077137178,1359945433,6164566990,2547756304,200,87524917,914093813,29107366632,1420676464,29903552576,12408329135,945562040,24559288140,687385106,25514527687,89170324]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr319,lpd88ba0e9dcr277,lpd88ba0e9dcr320,lpd88ba0e9dcr279],[60,60010073700,331451511060,464636157648,129692800096,353708089532,330992791224,407425480344,6000,32723671620,48151974960,299990698720,42620293920,730946865384,20769963987,28366861200,653698788252,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr205,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr320,lpd88ba0e9dcr291],[60,60010073700,331451511060,464636157648,129692800096,353708089532,330992791224,407425480344,6000,32723671620,48151974960,299990698720,42620293920,730946865384,126492100767,28366861200,653698788252,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr320,lpd88ba0e9dcr292,lpd88ba0e9dcr293,lpd88ba0e9dcr291],[60,60010073700,331451511060,464636157648,129692800096,353708089532,330992791224,407425480344,6000,32723671620,48151974960,299990698720,126492100767,28366861200,653698788252,730946865384,-42620293920,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr320,lpd88ba0e9dcr294,lpd88ba0e9dcr295,lpd88ba0e9dcr291],[60,60010073700,331451511060,464636157648,129692800096,353708089532,330992791224,407425480344,6000,32723671620,48151974960,299990698720,126492100767,28366861200,653698788252,-716740100744,14206764640,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr222,lpd88ba0e9dcr290,lpd88ba0e9dcr320,lpd88ba0e9dcr296,lpd88ba0e9dcr297,lpd88ba0e9dcr291],[60,60010073700,331451511060,464636157648,129692800096,353708089532,330992791224,407425480344,6000,32723671620,48151974960,299990698720,126492100767,28366861200,653698788252,688326571464,42620293920,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr240,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr299,lpd88ba0e9dcr321,lpd88ba0e9dcr322,lpd88ba0e9dcr301,lpd88ba0e9dcr270,lpd88ba0e9dcr291],[4,4000671580,110521673756,33665142384,5095512608,400,2181578108,3210131664,47033142092,2181578108,2841352928,37120125416,38430047408,12841779904,64084114148,1891124080,15184571083,1374770212]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr240,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr299,lpd88ba0e9dcr321,lpd88ba0e9dcr322,lpd88ba0e9dcr323,lpd88ba0e9dcr324,lpd88ba0e9dcr291],[4,4000671580,110521673756,33665142384,5095512608,400,2181578108,3210131664,47033142092,2181578108,2841352928,37120125416,38430047408,12841779904,64084114148,9511198843,1891124080,1374770212]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr240,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr299,lpd88ba0e9dcr321,lpd88ba0e9dcr322,lpd88ba0e9dcr325,lpd88ba0e9dcr290,lpd88ba0e9dcr291],[4,4000671580,110521673756,33665142384,5095512608,400,2181578108,3210131664,47033142092,2181578108,2841352928,37120125416,38430047408,12841779904,64084114148,9511198843,1891124080,1374770212]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr302,lpd88ba0e9dcr203,lpd88ba0e9dcr326,lpd88ba0e9dcr327,lpd88ba0e9dcr328,lpd88ba0e9dcr308],[6,4262029392,9322337434,26706510220,7800858969,15444127881,600,3272367162,4815197496,80366814624,155992495580,23822813672,3508460545,6001007370,2836686120,54474899021,54474899021,2062155318]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr302,lpd88ba0e9dcr329,lpd88ba0e9dcr330,lpd88ba0e9dcr327,lpd88ba0e9dcr331,lpd88ba0e9dcr311],[6,4262029392,9322337434,26706510220,7800858969,15444127881,600,3272367162,4815197496,80366814624,155992495580,23822813672,3508460545,6001007370,2836686120,54474899021,54474899021,2062155318]⟩]
private theorem lpd88ba0e9dck18:FQ.allOk 17 lpd88ba0e9dcc18=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc19:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr284,lpd88ba0e9dcr302,lpd88ba0e9dcr287,lpd88ba0e9dcr329,lpd88ba0e9dcr305,lpd88ba0e9dcr327,lpd88ba0e9dcr332,lpd88ba0e9dcr311],[6,4262029392,9322337434,26706510220,7800858969,15444127881,600,3272367162,4815197496,80366814624,23822813672,3508460545,61907100504,6001007370,2836686120,54474899021,54474899021,2062155318]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr46,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr333,lpd88ba0e9dcr334,lpd88ba0e9dcr335,lpd88ba0e9dcr267,lpd88ba0e9dcr203,lpd88ba0e9dcr336,lpd88ba0e9dcr291],[12,8524058784,401796780750,222969206350,30859470458,1200,6544734324,9630394992,53577876416,190737825540,169988439070,103698136858,132681278118,-157276013274,51834675777,12002014740,5673372240,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr333,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr307,lpd88ba0e9dcr269,lpd88ba0e9dcr308,lpd88ba0e9dcr337,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr338],[2,1420676464,2000335790,18325243104,16404832122,200,1090789054,1605065832,9476294213,-9476294213,1683111742,2164125793,945562040,687385106,41047453574,22094817148,29999069872,20524677915]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr205,lpd88ba0e9dcr335,lpd88ba0e9dcr307,lpd88ba0e9dcr269,lpd88ba0e9dcr308,lpd88ba0e9dcr109,lpd88ba0e9dcr339,lpd88ba0e9dcr340],[20,14206764640,20003357900,110483837020,154878719216,110330930408,135808493448,2000,10907890540,299990698720,229442190488,-217899596084,42164033589,9455620400,6873851060,56765966208,16050658320,217899596084]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr196,lpd88ba0e9dcr314,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr307,lpd88ba0e9dcr269,lpd88ba0e9dcr308,lpd88ba0e9dcr84,lpd88ba0e9dcr341,lpd88ba0e9dcr235,lpd88ba0e9dcr309],[4,2841352928,4000671580,243454807076,5095512608,400,3210131664,2181578108,203718401120,64084114148,169439628632,-9511198843,1891124080,1374770212,-83718413120,61902536040,59998139744,179440055608]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr205,lpd88ba0e9dcr333,lpd88ba0e9dcr335,lpd88ba0e9dcr342,lpd88ba0e9dcr203,lpd88ba0e9dcr225,lpd88ba0e9dcr343],[60,42620293920,717260917232,78826751476,97591483456,716802197396,21616074172,6000,32723671620,48151974960,267889382080,688326571464,385809406172,-653698788252,126492100767,60010073700,28366861200,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr317,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr310,lpd88ba0e9dcr206,lpd88ba0e9dcr311,lpd88ba0e9dcr344,lpd88ba0e9dcr345],[6,4262029392,6001007370,120065892686,18209666600,7643268912,600,3272367162,4815197496,26788938208,28090109112,33145151106,-44998604808,17742028581,2836686120,2062155318,101856370086,314259034748]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr310,lpd88ba0e9dcr206,lpd88ba0e9dcr311,lpd88ba0e9dcr312,lpd88ba0e9dcr235,lpd88ba0e9dcr346],[4,2841352928,4000671580,37905272852,227365315304,5095512608,400,2181578108,3210131664,119999988000,37905176852,117081754040,-5148042627,1891124080,1374770212,135808493448,59998139744,37905176852]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr205,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr310,lpd88ba0e9dcr206,lpd88ba0e9dcr311,lpd88ba0e9dcr235,lpd88ba0e9dcr347],[20,14206764640,20003357900,53717870812,211644685424,110330930408,135808493448,2000,10907890540,16050658320,229442190488,56765966208,-217899596084,42164033589,9455620400,6873851060,299990698720,217899596084]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr243,lpd88ba0e9dcr46,lpd88ba0e9dcr240,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr196,lpd88ba0e9dcr314,lpd88ba0e9dcr205,lpd88ba0e9dcr335,lpd88ba0e9dcr310,lpd88ba0e9dcr206,lpd88ba0e9dcr311,lpd88ba0e9dcr235,lpd88ba0e9dcr348],[4,2841352928,4000671580,433336627736,360953155236,17070617476,168076990488,173172503096,400,3210131664,2181578108,411980416696,-226625908516,77075052705,1891124080,1374770212,59998139744,228807486624]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr209,lpd88ba0e9dcr205,lpd88ba0e9dcr335,lpd88ba0e9dcr310,lpd88ba0e9dcr206,lpd88ba0e9dcr311,lpd88ba0e9dcr339,lpd88ba0e9dcr340],[20,14206764640,20003357900,110483837020,154878719216,110330930408,135808493448,2000,10907890540,243224732512,56765966208,229442190488,-217899596084,42164033589,9455620400,6873851060,16050658320,217899596084]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr354,lpd88ba0e9dcr355],[12,8524058784,15286537824,1200,212081076488,668966901084,613423697224,-121533298893,12002014740,5673372240,6544734324,4124310636,311095050320,425642126312,359999964000,147644160600,16548542304,162567311088]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr356,lpd88ba0e9dcr355],[12,8524058784,15286537824,1200,145886907272,449698715556,439664003032,-87401930391,12002014740,5673372240,2407598748,4124310636,224215203224,380133634976,359999964000,155918431752,4137135576,191527260120]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr317,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr287,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr350,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr354,lpd88ba0e9dcr357],[2,1420676464,106040538244,5453945270,2547756304,200,20635700168,2000335790,945562040,1090789054,7618071063,687385106,16502328972,24685617764,59999994000,24607360100,2758090384,84399931666]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr350,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr358,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr359],[4,2841352928,212081076488,5095512608,400,168799863332,378871127000,4000671580,1891124080,2181578108,-26963823707,1374770212,33004657944,5516180768,386970962192,119999988000,49214720200,157891972792]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr202,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr358,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr360,lpd88ba0e9dcr15],[12,8524058784,1200,217176589096,506399589996,267907024616,-80891471121,12002014740,5673372240,6544734324,4124310636,316190562928,16548542304,75029941096,359999964000,147644160600,177853848912,15286537824]⟩]
private theorem lpd88ba0e9dck19:FQ.allOk 17 lpd88ba0e9dcc19=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc20:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr358,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr27],[12,8524058784,177853848912,1200,157891972792,506399589996,505045489832,-80891471121,12002014740,5673372240,6544734324,4124310636,256905946624,16548542304,371453022616,359999964000,147644160600,162567311088]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr15,lpd88ba0e9dcr345,lpd88ba0e9dcr361],[4,2841352928,400,1379045192,27488477176,5391709772,52054819880,8372033915,4000671580,1891124080,802532916,1374770212,49214720200,92511510824,51972810584,5095512608,135720496104,97213984344]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr27,lpd88ba0e9dcr361],[4,2841352928,108232018928,400,1379045192,5391709772,52054819880,8372033915,4000671580,1891124080,802532916,1374770212,27488477176,76703197376,119999988000,51972810584,103136506320,97213984344]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr317,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr287,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr350,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr362,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr15,lpd88ba0e9dcr357],[2,1420676464,22415959282,1090789054,200,1090789054,20635700168,2000335790,945562040,3254914847,687385106,12139172756,1605065832,37775086412,59999994000,26788938208,2547756304,32042057074]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr202,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr352,lpd88ba0e9dcr362,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr363,lpd88ba0e9dcr15,lpd88ba0e9dcr345],[12,8524058784,1200,104195479064,37905176852,113715530556,199624554712,-15444127881,12002014740,5673372240,4124310636,9630394992,179994419232,255804484936,160733629248,6544734324,15286537824,327862468244]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr362,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr363,lpd88ba0e9dcr27],[12,8524058784,223666989180,1200,37905176852,113715530556,199624554712,-15444127881,12002014740,5673372240,4124310636,104195479064,9630394992,284189898296,359999964000,160733629248,6544734324,208380451356]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr364,lpd88ba0e9dcr365,lpd88ba0e9dcr357],[406,288397322192,517194529712,40600,1118630588378,5287727483514,3044905592008,10278858318120,2722996729985,406068165370,191949094120,385255000726,139539176518,6892271298486,2237261176756,1282455411142,1215191639008,37341336962566]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr366,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr367,lpd88ba0e9dcr235,lpd88ba0e9dcr355],[4,2841352928,226462764920,5095512608,400,1379045192,346462752920,5391709772,89919851848,411734227272,-104027780895,4000671580,1891124080,802532916,1374770212,139134572048,51972810584,352385274896]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr367,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr364,lpd88ba0e9dcr357],[32,22730823424,40764100864,3200,55992287460,568665653084,88093604100,506358410888,100696215763,32005372640,15128992640,6420263328,10998161696,303797909752,391334250916,415782484672,44959925924,1272271059916]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr366,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr367,lpd88ba0e9dcr235,lpd88ba0e9dcr368,lpd88ba0e9dcr355],[4,2841352928,294035979328,5095512608,400,414035967328,4012664580,111984574920,497235029176,-132642968629,4000671580,1891124080,802532916,1374770212,163957385504,51972810584,1379045192,477878387368]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr367,lpd88ba0e9dcr109,lpd88ba0e9dcr235,lpd88ba0e9dcr357],[4,2841352928,76703197376,103136506320,5095512608,400,1379045192,5391709772,52054819880,8372033915,4000671580,1891124080,802532916,1374770212,49214720200,119999988000,51972810584,97213984344]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr289,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr366,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr109,lpd88ba0e9dcr355,lpd88ba0e9dcr369],[12,8524058784,15286537824,1200,4137135576,155918431752,343715398520,16175129316,130624983496,678664393624,-138165127625,12002014740,5673372240,2407598748,4124310636,16284565480,361482964448,278269144096]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr289,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr351,lpd88ba0e9dcr352,lpd88ba0e9dcr109,lpd88ba0e9dcr357,lpd88ba0e9dcr369],[4,2841352928,27488477176,103136506320,5095512608,400,1379045192,51972810584,5391709772,52054819880,8372033915,4000671580,1891124080,802532916,1374770212,119999988000,97213984344,49214720200]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr246,lpd88ba0e9dcr370,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr371,lpd88ba0e9dcr355],[1,710338232,1273878152,100,7499767468,13420665913,37159181910,-5628270060,1000167895,472781020,6697234552,13420665913,343692553,32365523677,60785724526,16579331087,545394527,17365037613]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr317,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr287,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr246,lpd88ba0e9dcr372,lpd88ba0e9dcr350,lpd88ba0e9dcr352,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109,lpd88ba0e9dcr357],[2,1420676464,30776093518,5453945270,2547756304,200,14999534936,20635700168,2000335790,945562040,13394469104,545394527,2164125793,687385106,11048383702,19231672494,59999994000,40768369506]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr246,lpd88ba0e9dcr373,lpd88ba0e9dcr370,lpd88ba0e9dcr372,lpd88ba0e9dcr352,lpd88ba0e9dcr367],[4,2841352928,136761528587,5095512608,400,29999069872,105069772517,46222314776,133716029888,-16055933167,4000671580,1891124080,26788938208,20384208753,14930215483,1090789054,1374770212,73496782900]⟩]
private theorem lpd88ba0e9dck20:FQ.allOk 17 lpd88ba0e9dcc20=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc21:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr243,lpd88ba0e9dcr4,lpd88ba0e9dcr317,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr246,lpd88ba0e9dcr374,lpd88ba0e9dcr352,lpd88ba0e9dcr109,lpd88ba0e9dcr15,lpd88ba0e9dcr357],[4,2841352928,21534794756,110279261804,8183288792,400,29999069872,-19091179332,3089041672,14554991689,4000671580,1891124080,26788938208,1090789054,1374770212,141815769080,5095512608,122443699424]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr350,lpd88ba0e9dcr203,lpd88ba0e9dcr324,lpd88ba0e9dcr246,lpd88ba0e9dcr375,lpd88ba0e9dcr376,lpd88ba0e9dcr352],[12,8524058784,158769932032,158113545252,15286537824,1200,89997209616,518113509252,234256690120,620946665988,428680772504,-80891471121,12002014740,5673372240,80366814624,114547075992,6544734324,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr315,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr351,lpd88ba0e9dcr291,lpd88ba0e9dcr353,lpd88ba0e9dcr379,lpd88ba0e9dcr178],[428,304024763296,428071859060,545219849056,42800,113352590888,1830893414392,3661848059554,9868384688498,2752276325402,9505416974732,1978308409545,202350276560,120076266668,147100412684,6739936096010,136820978624,5318206045976]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr240,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr315,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr351,lpd88ba0e9dcr291,lpd88ba0e9dcr353,lpd88ba0e9dcr178,lpd88ba0e9dcr109],[36,25572176352,36006044220,102615733968,45859613472,3600,12411406728,155918431752,343614763616,923451247044,843886042648,143383159539,17020116720,7222796244,12372931908,591011058200,722106676496,821465726280]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr351,lpd88ba0e9dcr291,lpd88ba0e9dcr367,lpd88ba0e9dcr109,lpd88ba0e9dcr235],[4,2841352928,4000671580,109107858824,5922521976,5095512608,400,1379045192,32404661448,102605694116,116864142776,15931462171,1891124080,802532916,1374770212,49214720200,119999988000,51972810584]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr289,lpd88ba0e9dcr284,lpd88ba0e9dcr335,lpd88ba0e9dcr366,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr351,lpd88ba0e9dcr291,lpd88ba0e9dcr367,lpd88ba0e9dcr380],[4,2841352928,4000671580,226462764920,5095512608,400,1379045192,51972810584,346462752920,5391709772,89919851848,411734227272,104027780895,1891124080,802532916,1374770212,139134572048,352385274896]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr289,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr381,lpd88ba0e9dcr378,lpd88ba0e9dcr351,lpd88ba0e9dcr291,lpd88ba0e9dcr109,lpd88ba0e9dcr340,lpd88ba0e9dcr382],[1,710338232,1000167895,6872119294,25784126580,1273878152,100,344761298,12993202646,-4803912582,710024920,3630968485,472781020,200633229,343692553,29999997000,6151840025,30455336111]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr246,lpd88ba0e9dcr373,lpd88ba0e9dcr372,lpd88ba0e9dcr291],[12,8524058784,12002014740,33843812404,37662995308,227974299200,15286537824,1200,89997209616,65170161428,146993565800,254154523864,48167799501,5673372240,80366814624,32446489808,3272367162,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr366,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr246,lpd88ba0e9dcr374,lpd88ba0e9dcr291],[12,8524058784,12002014740,6059464472,15286537824,1200,89997209616,33289448780,14369322,-32680563654,98039464615,48939731863,254154523864,48167799501,5673372240,80366814624,3272367162,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr325,lpd88ba0e9dcr378,lpd88ba0e9dcr246,lpd88ba0e9dcr375,lpd88ba0e9dcr376,lpd88ba0e9dcr291],[12,8524058784,12002014740,158769932032,158113545252,15286537824,1200,89997209616,518113509252,234256690120,620946665988,428680772504,80891471121,5673372240,80366814624,114547075992,6544734324,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr287,lpd88ba0e9dcr290,lpd88ba0e9dcr383,lpd88ba0e9dcr351,lpd88ba0e9dcr291],[12,8524058784,12002014740,49204510568,99027751032,15286537824,1200,4137135576,51972810584,133232995688,99972074728,264118542916,43698539432,252162987928,5673372240,47794386513,2407598748,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr287,lpd88ba0e9dcr290,lpd88ba0e9dcr383,lpd88ba0e9dcr246,lpd88ba0e9dcr373,lpd88ba0e9dcr372,lpd88ba0e9dcr291],[12,8524058784,12002014740,33843812404,37662995308,227974299200,15286537824,1200,89997209616,65170161428,146993565800,254154523864,5673372240,48167799501,80366814624,32446489808,3272367162,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr366,lpd88ba0e9dcr287,lpd88ba0e9dcr290,lpd88ba0e9dcr383,lpd88ba0e9dcr246,lpd88ba0e9dcr374,lpd88ba0e9dcr291],[12,8524058784,12002014740,6059464472,15286537824,1200,89997209616,33289448780,14369322,-32680563654,98039464615,48939731863,254154523864,5673372240,48167799501,80366814624,3272367162,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr287,lpd88ba0e9dcr290,lpd88ba0e9dcr383,lpd88ba0e9dcr246,lpd88ba0e9dcr375,lpd88ba0e9dcr376,lpd88ba0e9dcr291],[12,8524058784,12002014740,158769932032,158113545252,15286537824,1200,89997209616,518113509252,234256690120,620946665988,428680772504,5673372240,80891471121,80366814624,114547075992,6544734324,4124310636]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr333,lpd88ba0e9dcr335,lpd88ba0e9dcr316,lpd88ba0e9dcr293,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr384],[60,60010073700,717260917232,78826751476,97591483456,716802197396,21616074172,6000,32723671620,48151974960,267889382080,385809406172,-653698788252,-730946865384,-42620293920,28366861200,20621553180,126492100767]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr333,lpd88ba0e9dcr335,lpd88ba0e9dcr316,lpd88ba0e9dcr293,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr385,lpd88ba0e9dcr203],[60,717260917232,78826751476,97591483456,716802197396,21616074172,6000,32723671620,48151974960,267889382080,385809406172,-653698788252,-730946865384,-42620293920,28366861200,20621553180,126492100767,60010073700]⟩]
private theorem lpd88ba0e9dck21:FQ.allOk 17 lpd88ba0e9dcc21=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc22:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr314,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr316,lpd88ba0e9dcr293,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr386,lpd88ba0e9dcr351],[12,12002014740,49204510568,99027751032,15286537824,1200,4137135576,51972810584,133232995688,99972074728,264118542916,43698539432,243638929144,-8524058784,5673372240,4124310636,47794386513,2407598748]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr316,lpd88ba0e9dcr293,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr386,lpd88ba0e9dcr246,lpd88ba0e9dcr373,lpd88ba0e9dcr372],[12,12002014740,33843812404,37662995308,227974299200,15286537824,1200,89997209616,65170161428,146993565800,245630465080,-8524058784,5673372240,4124310636,48167799501,80366814624,32446489808,3272367162]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr366,lpd88ba0e9dcr316,lpd88ba0e9dcr293,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr386,lpd88ba0e9dcr246,lpd88ba0e9dcr374],[12,12002014740,6059464472,15286537824,1200,89997209616,33289448780,14369322,-32680563654,98039464615,48939731863,245630465080,-8524058784,5673372240,4124310636,48167799501,80366814624,3272367162]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr46,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr208,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr316,lpd88ba0e9dcr293,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr386,lpd88ba0e9dcr246,lpd88ba0e9dcr375,lpd88ba0e9dcr376],[12,12002014740,158769932032,158113545252,15286537824,1200,89997209616,518113509252,234256690120,620946665988,420156713720,-8524058784,5673372240,4124310636,80891471121,80366814624,114547075992,6544734324]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr333,lpd88ba0e9dcr335,lpd88ba0e9dcr294,lpd88ba0e9dcr295,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr387],[60,60010073700,717260917232,78826751476,97591483456,716802197396,21616074172,6000,32723671620,48151974960,267889382080,385809406172,-653698788252,-716740100744,14206764640,28366861200,20621553180,126492100767]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr197,lpd88ba0e9dcr315,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr294,lpd88ba0e9dcr295,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr388,lpd88ba0e9dcr203],[84,648977037736,1083398908740,107005764768,8400,45813140268,67412764944,186849111936,482270015520,184944922252,72564751236,402426668352,232270279528,19889470496,39713605680,28870174452,-54606012783,84014103180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr317,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr196,lpd88ba0e9dcr314,lpd88ba0e9dcr315,lpd88ba0e9dcr284,lpd88ba0e9dcr349,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr294,lpd88ba0e9dcr295,lpd88ba0e9dcr225,lpd88ba0e9dcr343,lpd88ba0e9dcr389],[84,84014103180,88229391572,14129390124,107005764768,8400,67412764944,45813140268,419986978208,899605100096,477989235916,1045664479684,300101917424,1006292481768,19889470496,39713605680,28870174452,199735175703]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr273,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr315,lpd88ba0e9dcr333,lpd88ba0e9dcr335,lpd88ba0e9dcr377,lpd88ba0e9dcr296,lpd88ba0e9dcr297,lpd88ba0e9dcr225,lpd88ba0e9dcr343],[6,6001007370,37994864852,75345128890,77221602088,12650572715,10594414135,600,3272367162,4815197496,26788938208,4849713746,-31638651954,42164033589,1370203404,4262029392,2836686120,2062155318]⟩]
private theorem lpd88ba0e9dck22:FQ.allOk 17 lpd88ba0e9dcc22=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc23:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr205,lpd88ba0e9dcr302,lpd88ba0e9dcr203,lpd88ba0e9dcr326,lpd88ba0e9dcr390,lpd88ba0e9dcr391,lpd88ba0e9dcr308],[60,42620293920,331451511060,464636157648,129692800096,353708089532,78008589690,154441278810,6000,32723671620,48151974960,299990698720,688326571464,252984201534,60010073700,28366861200,163424697063,163424697063,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr205,lpd88ba0e9dcr302,lpd88ba0e9dcr329,lpd88ba0e9dcr330,lpd88ba0e9dcr390,lpd88ba0e9dcr392,lpd88ba0e9dcr311],[60,42620293920,331451511060,464636157648,129692800096,353708089532,78008589690,154441278810,6000,32723671620,48151974960,299990698720,688326571464,252984201534,60010073700,28366861200,163424697063,163424697063,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr205,lpd88ba0e9dcr302,lpd88ba0e9dcr329,lpd88ba0e9dcr305,lpd88ba0e9dcr390,lpd88ba0e9dcr393,lpd88ba0e9dcr311],[60,42620293920,331451511060,464636157648,129692800096,353708089532,78008589690,154441278810,6000,32723671620,48151974960,299990698720,688326571464,252984201534,60010073700,28366861200,163424697063,163424697063,20621553180]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr191,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr192,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr210,lpd88ba0e9dcr219,lpd88ba0e9dcr302,lpd88ba0e9dcr303,lpd88ba0e9dcr394,lpd88ba0e9dcr287,lpd88ba0e9dcr305,lpd88ba0e9dcr390,lpd88ba0e9dcr306],[18,12786088176,99435453318,219080729103,20416280685,22929806736,1800,9817101486,14445592488,72012088440,10999644546,21477859491,36362685206,161268558368,18003022110,41697124632,8510058360,18003022110,6186465954]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr4,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr289,lpd88ba0e9dcr208,lpd88ba0e9dcr209,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr302,lpd88ba0e9dcr395,lpd88ba0e9dcr292,lpd88ba0e9dcr396,lpd88ba0e9dcr397,lpd88ba0e9dcr327,lpd88ba0e9dcr332,lpd88ba0e9dcr398],[6,36028847654,7800858969,15444127881,600,3272367162,9322337434,4815197496,71044477190,4262029392,33145151106,3508460545,6001007370,16896434352,2062155318,2836686120,45964840661,35839522655,8510058360]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr4,lpd88ba0e9dcr193,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr208,lpd88ba0e9dcr210,lpd88ba0e9dcr219,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr302,lpd88ba0e9dcr303,lpd88ba0e9dcr292,lpd88ba0e9dcr396,lpd88ba0e9dcr397,lpd88ba0e9dcr327,lpd88ba0e9dcr399,lpd88ba0e9dcr400,lpd88ba0e9dcr398],[6,94796073099,7643268912,600,3272367162,4815197496,30888255762,24739279431,4262029392,33145151106,8656503172,56114409103,16896434352,2062155318,2836686120,389953767,6001007370,3734356869,8510058360]⟩]
private theorem lpd88ba0e9dck23:FQ.allOk 18 lpd88ba0e9dcc23=true:=by decide +kernel
@[reducible] private noncomputable def lpd88ba0e9dcc24:List FQ.C:=[⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr302,lpd88ba0e9dcr203,lpd88ba0e9dcr394,lpd88ba0e9dcr292,lpd88ba0e9dcr401,lpd88ba0e9dcr402,lpd88ba0e9dcr390,lpd88ba0e9dcr403],[60,331451511060,464636157648,129692800096,353708089532,78008589690,154441278810,6000,32723671620,48151974960,299990698720,42620293920,252984201534,22929066597,37081007103,730946865384,20621553180,28366861200,78324113463,85100583600]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr198,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr404,lpd88ba0e9dcr394,lpd88ba0e9dcr292,lpd88ba0e9dcr401,lpd88ba0e9dcr402,lpd88ba0e9dcr390,lpd88ba0e9dcr405],[9,43861994353,87323891075,27967083869,37214615283,48679518651,900,4908550743,7222796244,32784824167,36641341923,6393044088,42497074229,51026653659,9001511055,86096559564,3093232977,4255029180,15187977009,12765087540]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr46,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr275,lpd88ba0e9dcr404,lpd88ba0e9dcr394,lpd88ba0e9dcr292,lpd88ba0e9dcr406,lpd88ba0e9dcr397,lpd88ba0e9dcr405,lpd88ba0e9dcr407,lpd88ba0e9dcr390],[6,33145151106,41579871828,3201792136,28045193048,30657407154,38300676066,600,3272367162,4815197496,29999069872,4262029392,45713096370,6001007370,74940697272,2062155318,2836686120,6104679921,1980369285,14511065730]⟩,⟨[lpd88ba0e9dcr272,lpd88ba0e9dcr227,lpd88ba0e9dcr4,lpd88ba0e9dcr317,lpd88ba0e9dcr33,lpd88ba0e9dcr288,lpd88ba0e9dcr202,lpd88ba0e9dcr195,lpd88ba0e9dcr196,lpd88ba0e9dcr315,lpd88ba0e9dcr198,lpd88ba0e9dcr275,lpd88ba0e9dcr284,lpd88ba0e9dcr302,lpd88ba0e9dcr394,lpd88ba0e9dcr292,lpd88ba0e9dcr406,lpd88ba0e9dcr397,lpd88ba0e9dcr408,lpd88ba0e9dcr390],[6,44486516470,42447866306,32114979662,7800858969,15444127881,600,3272367162,4815197496,25929283258,12209359842,4262029392,867994478,22856548185,6001007370,74940697272,2062155318,2836686120,4124310636,14511065730]⟩]
private theorem lpd88ba0e9dck24:FQ.allOk 19 lpd88ba0e9dcc24=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x100:MixRules62 .psi 256 ⟨28115209978,26841331826,-29999997000,5148042627,19327786522,-24475813149,-4328251586,0,710338232,30000005000,545394527,802532916,-10317850084,100,1000167895,0,472781020⟩ 343692553:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd88ba0e9dck11 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd88ba0e9dck11 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpd88ba0e9dck7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 T (513) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ur erz az hz.hw z0x0 z0x1 d1x1 d2x1 d4x0
       ·exact False.elim (FQ.f2 lpd88ba0e9dck1 0 un d3x0 d4x0)
      ·rcases splitGap53 h.modT (by decide) (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1 d3x0 d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 2 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.q.ha h.bi h.cz h.pay.floor re ezr erz z0x0 z0x1 d2x1 d4x0 d5x0
        ·rcases splitGap53 h.modT (by decide) (130) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (440) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz erz az z0x0 z0x1 d1x1 d2x1 d5x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor erz az z0x0 z0x1 d1x1 d2x1 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d2x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 5 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 6 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 8 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 11 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz ut av erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 12 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 15 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ue ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.q.ha h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 1 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 15 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck14 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpd88ba0e9dck0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpd88ba0e9dck2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 7 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpd88ba0e9dck7 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ez ezr erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpd88ba0e9dck7 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ur ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd88ba0e9dck11 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd88ba0e9dck11 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpd88ba0e9dck11 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (255) with d3x0|d3x0
      ·rcases step53 p (10189) with d4x0|d4x0
       ·rcases step53 w (-2566) with d5x0|d5x0
        ·exact False.elim (FQ.f7 lpd88ba0e9dck6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lpd88ba0e9dck5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.cz h.pay.floor ut av cm hg z0x1 d0x0 d1x1 d2x0 d3x0 d6x0
       ·rcases step53 w (-2566) with d5x0|d5x0
        ·rcases step53 p (10193) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lpd88ba0e9dck8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK uk lf d2x0 d3x0 d5x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-49) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 9 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 10 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d5x0 d7x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lpd88ba0e9dck5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 11 ζ h.q.hL h.q.he.2 h.q.hK h.bi h.cz ut cm hg ie z0x1 d0x0 d1x1 d2x0 d3x0 d4x0 d6x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitMultiple53 hb0 (by decide) (-49) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 12 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hK h.bi h.cz ut uv ie lf z0x1 d1x1 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 1 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.floor ut uv av ie z0x1 d1x1 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 2 ζ h.q.hL h.q.hv.2 h.q.hK h.bi h.cz h.pay.floor ut uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 3 ζ h.q.hL h.q.hv.2 h.q.hK h.bi h.cz h.pay.floor ut uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 4 ζ h.q.hL h.q.hv.2 h.q.hK h.bi h.cz h.pay.floor ut uv av ie lf z0x1 d0x0 d1x1 d2x0 d4x0 d4x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 5 ζ h.q.hL h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.pos h.pay.floor uk cm hg ie z0x1 d0x0 d1x1 d2x1 d2x2
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 13 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 14 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck16 15 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck17 0 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpd88ba0e9dck2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck17 1 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpd88ba0e9dck2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpd88ba0e9dck2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 11 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 12 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 13 ζ h.q.hL h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpd88ba0e9dck23 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpd88ba0e9dck1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpd88ba0e9dck23 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck18 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpd88ba0e9dck1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpd88ba0e9dck23 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpd88ba0e9dck1 3 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpd88ba0e9dck23 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck17 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk ur hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpd88ba0e9dck24 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpd88ba0e9dck24 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm ie hk lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpd88ba0e9dck24 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd88ba0e9dck23 4 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lpd88ba0e9dck24 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm ie hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpd88ba0e9dck23 5 ζ h.q.hi h.bi h.cz h.pay.pos ut uk ur cm ie hs rv g0x0 y2 y d0x0 d1x0 d1x1 d2x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpd88ba0e9dck7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpd88ba0e9dck7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 1 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpd88ba0e9dck8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpd88ba0e9dck8 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck17 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d2x0 d3x1 d3x2
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpd88ba0e9dck5 1 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpd88ba0e9dck7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lpd88ba0e9dck8 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 6 ζ h.q.hc h.q.hL h.q.hv.2 h.q.ha h.bi h.cz h.pay.pos ut av hg ie high.eq wax0 wax2 d0x2 d2x0 d3x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpd88ba0e9dck1 4 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpd88ba0e9dck17 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 wax2 d0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 d0x2 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax2 d0x2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpd88ba0e9dck5 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (86) with d8x0|d8x0
            ·rcases step53 p (322) with d9x0|d9x0
             ·rcases step53 k (213) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 11 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
              ·exact False.elim (FQ.f10 lpd88ba0e9dck9 0 h.q.he.2 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0)
             ·rcases step53 k (213) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 12 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 13 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 a (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 14 ζ h.q.hc h.q.hi h.bi h.cz high.eq g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck19 15 ζ h.q.hc h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 0 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d10x0
           ·exact False.elim (FQ.f6 lpd88ba0e9dck5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d6x4)
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpd88ba0e9dck5 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (286) with d8x0|d8x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpd88ba0e9dck7 6 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d8x0 d10x0)
              ·rcases step53 T (355) with d11x0|d11x0
               ·rcases step53 p (271) with d12x0|d12x0
                ·exact False.elim (FQ.f11 lpd88ba0e9dck10 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d11x0 d12x0)
                ·rcases step53 k (212) with d13x0|d13x0
                 ·exact False.elim (FQ.f8 lpd88ba0e9dck7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d13x0)
                 ·exact False.elim (FQ.f10 lpd88ba0e9dck9 1 h.q.he.2 un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d10x0 d11x0 d13x0)
               ·rcases step53 k (212) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpd88ba0e9dck7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 1 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0 d7x0 d9x0 d10x0 d12x0
             ·rcases step53 T (355) with d10x0|d10x0
              ·rcases step53 p (271) with d11x0|d11x0
               ·exact False.elim (FQ.f11 lpd88ba0e9dck10 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d10x0 d11x0)
               ·rcases step53 k (212) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpd88ba0e9dck7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact False.elim (FQ.f11 lpd88ba0e9dck10 1 h.q.he.2 h.bi un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0 d12x0)
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpd88ba0e9dck7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 2 ζ h.q.hc h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d11x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (213) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lpd88ba0e9dck6 1 lm high.eq g0x0 wax0 d3x0 d5x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 3 ζ h.q.hc h.q.hi h.q.ha h.cz h.pay.floor g0x0 wax1 wax2 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 4 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 5 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lpd88ba0e9dck5 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f2 lpd88ba0e9dck1 5 un d4x0 d6x4)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (304) with d6x0|d6x0
          ·rcases step53 T (340) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f11 lpd88ba0e9dck10 2 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 6 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 7 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 8 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 9 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lpd88ba0e9dck8 4 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d6x0 d7x0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lpd88ba0e9dck6 2 h.q.hv.1 ya hg ie lm d3x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 11 ζ h.q.hc h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0 d8x0
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lpd88ba0e9dck4 0 hg high.eq wax0 d5x2 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0 d7x0
        ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lpd88ba0e9dck6 3 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (798) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpd88ba0e9dck8 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d5x0)
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 13 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 14 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f7 lpd88ba0e9dck6 4 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck20 15 ζ h.q.hc h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lpd88ba0e9dck7 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact False.elim (FQ.f4 lpd88ba0e9dck3 0 h.q.he.2 h.bi d0x1 d2x0 d3x0)
      ·exact False.elim (FQ.f6 lpd88ba0e9dck5 4 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (215) with d4x0|d4x0
         ·rcases step53 r (170) with d5x0|d5x0
          ·exact False.elim (FQ.f6 lpd88ba0e9dck5 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 2 ζ h.q.hc h.q.hL h.bi h.cz h.pay.floor av lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1 d3x0 d4x0 d5x0
         ·rcases step53 r (170) with d5x0|d5x0
          ·exact False.elim (FQ.f6 lpd88ba0e9dck5 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
          ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 3 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d5x0 d6x0
           ·exact False.elim (FQ.f2 lpd88ba0e9dck1 6 un d4x0 d6x4)
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d4x0 d5x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 5 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d1x1 d2x1 d3x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 eq7 y7 d1x1 d2x1 d4x0 d5x2 d6x0
         ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d4x4)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 12 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck21 15 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpd88ba0e9dck0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 0 ζ h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 2 ζ h.q.hL h.q.hi h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 3 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 3 ζ h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 5 ζ h.q.he.1 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 6 ζ h.q.hL h.q.he.1 h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpd88ba0e9dck22 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x100

section ProofsLocalPay72PriceProofG25663x227tr4
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpa19747c3f9r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpa19747c3f9r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpa19747c3f9r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpa19747c3f9r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpa19747c3f9r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpa19747c3f9r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpa19747c3f9r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lpa19747c3f9r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r9:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpa19747c3f9r10:FQ.R:=.le (.v 1) (.k 355)
private noncomputable def lpa19747c3f9r11:FQ.R:=.le (.mul (4) (.add (.k 88) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpa19747c3f9r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpa19747c3f9r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpa19747c3f9r14:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpa19747c3f9r15:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpa19747c3f9r16:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpa19747c3f9r17:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lpa19747c3f9r18:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r19:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpa19747c3f9r20:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpa19747c3f9r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpa19747c3f9r22:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpa19747c3f9r23:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpa19747c3f9r24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r25:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lpa19747c3f9r26:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 4)
private noncomputable def lpa19747c3f9r27:FQ.R:=.le (.v 3) (.k 172)
private noncomputable def lpa19747c3f9r28:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpa19747c3f9r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpa19747c3f9r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r31:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpa19747c3f9r32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpa19747c3f9r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpa19747c3f9r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpa19747c3f9r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpa19747c3f9r36:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpa19747c3f9r37:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpa19747c3f9r38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpa19747c3f9r39:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpa19747c3f9r40:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpa19747c3f9r41:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpa19747c3f9r42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpa19747c3f9r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpa19747c3f9r44:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpa19747c3f9r45:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpa19747c3f9r46:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpa19747c3f9r47:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpa19747c3f9r48:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpa19747c3f9r49:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpa19747c3f9r50:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpa19747c3f9r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpa19747c3f9r52:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpa19747c3f9r53:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpa19747c3f9r54:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpa19747c3f9r55:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpa19747c3f9r56:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpa19747c3f9r57:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpa19747c3f9r58:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lpa19747c3f9r59:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpa19747c3f9r60:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpa19747c3f9r61:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpa19747c3f9r62:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpa19747c3f9r63:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpa19747c3f9r64:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpa19747c3f9r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa19747c3f9r66:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpa19747c3f9r67:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpa19747c3f9r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpa19747c3f9r69:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpa19747c3f9r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r71:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpa19747c3f9r72:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa19747c3f9r73:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpa19747c3f9r74:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpa19747c3f9r75:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpa19747c3f9r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpa19747c3f9r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpa19747c3f9r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lpa19747c3f9r79:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lpa19747c3f9r80:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpa19747c3f9r81:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpa19747c3f9r82:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpa19747c3f9r83:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpa19747c3f9r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r85:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpa19747c3f9r86:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpa19747c3f9r87:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpa19747c3f9r88:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpa19747c3f9r89:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpa19747c3f9r90:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r91:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpa19747c3f9r92:FQ.R:=.le (.v 5) (.k 283)
private noncomputable def lpa19747c3f9r93:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 0)
private noncomputable def lpa19747c3f9r94:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpa19747c3f9r95:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lpa19747c3f9r96:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpa19747c3f9r97:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lpa19747c3f9r98:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lpa19747c3f9r99:FQ.R:=.eq (.v 1) (.k 256)
private noncomputable def lpa19747c3f9r100:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r101:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 4)) (.v 7)) (.mul (2) (.v 3)))
private noncomputable def lpa19747c3f9r102:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpa19747c3f9r103:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpa19747c3f9r104:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpa19747c3f9r105:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpa19747c3f9r106:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpa19747c3f9r107:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpa19747c3f9r108:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpa19747c3f9r109:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r110:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpa19747c3f9r111:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpa19747c3f9r112:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpa19747c3f9r113:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpa19747c3f9r114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r115:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpa19747c3f9r116:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpa19747c3f9r117:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpa19747c3f9r118:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def lpa19747c3f9r119:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lpa19747c3f9r120:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lpa19747c3f9r121:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r122:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lpa19747c3f9r123:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def lpa19747c3f9r124:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpa19747c3f9r125:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpa19747c3f9r126:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpa19747c3f9r127:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpa19747c3f9r128:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpa19747c3f9r129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r130:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpa19747c3f9r131:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpa19747c3f9r132:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpa19747c3f9r133:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpa19747c3f9r134:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r135:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpa19747c3f9r136:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpa19747c3f9r137:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpa19747c3f9r138:FQ.R:=.eq (.v 4) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r139:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3)))
private noncomputable def lpa19747c3f9r140:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 170))
private noncomputable def lpa19747c3f9r141:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def lpa19747c3f9r142:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpa19747c3f9r143:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpa19747c3f9r144:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpa19747c3f9r145:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpa19747c3f9r146:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r147:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpa19747c3f9r148:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpa19747c3f9r149:FQ.R:=.le (.v 10) (.k 283)
private noncomputable def lpa19747c3f9r150:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpa19747c3f9r151:FQ.R:=.le (.sub (.v 9) (.mul (2) (.v 1))) (.mul (4) (.k 88))
private noncomputable def lpa19747c3f9r152:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpa19747c3f9r153:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpa19747c3f9r154:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpa19747c3f9r155:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (18597875479) (.sub (.v 0) (.v 1))) (.mul (18597875479) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (2483992511) (.v 3))) (.mul (17516007889) (.sub (.v 4) (.v 5)))) (.mul (-20000000000) (.v 6))) (.mul (-2505942659) (.sub (.v 7) (.v 5)))) (.mul (800480228) (.v 8))) (.mul (750503256) (.v 9))) (.mul (1105549220) (.v 10))) (.mul (10) (.v 11))) (.mul (996805153) (.v 12))) (.mul (733194907) (.v 13))) (.mul (582177676) (.v 14))) (.k 0)
private noncomputable def lpa19747c3f9r156:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpa19747c3f9r157:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpa19747c3f9r158:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpa19747c3f9r159:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpa19747c3f9r160:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpa19747c3f9r161:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpa19747c3f9r162:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa19747c3f9r163:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpa19747c3f9r164:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpa19747c3f9r165:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpa19747c3f9r166:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpa19747c3f9r167:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpa19747c3f9r168:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpa19747c3f9r169:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpa19747c3f9r170:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpa19747c3f9r171:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpa19747c3f9r172:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpa19747c3f9r173:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpa19747c3f9r174:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpa19747c3f9r175:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpa19747c3f9r176:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpa19747c3f9r177:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpa19747c3f9r178:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpa19747c3f9r179:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpa19747c3f9r180:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpa19747c3f9r181:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpa19747c3f9r182:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lpa19747c3f9r183:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpa19747c3f9r184:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpa19747c3f9r185:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lpa19747c3f9r186:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpa19747c3f9r187:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpa19747c3f9r188:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa19747c3f9r189:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpa19747c3f9r190:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 130))
private noncomputable def lpa19747c3f9r191:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def lpa19747c3f9r192:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpa19747c3f9r193:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpa19747c3f9r194:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def lpa19747c3f9r195:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpa19747c3f9r196:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpa19747c3f9r197:FQ.R:=.le (.mul (4) (.add (.k 130) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa19747c3f9r198:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpa19747c3f9r199:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpa19747c3f9r200:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpa19747c3f9r201:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lpa19747c3f9r202:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpa19747c3f9r203:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpa19747c3f9r204:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpa19747c3f9r205:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lpa19747c3f9r206:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r207:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpa19747c3f9r208:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa19747c3f9r209:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa19747c3f9r210:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa19747c3f9r211:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa19747c3f9r212:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa19747c3f9r213:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpa19747c3f9r214:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r215:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpa19747c3f9r216:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpa19747c3f9r217:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpa19747c3f9r218:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpa19747c3f9r219:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpa19747c3f9r220:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpa19747c3f9r221:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r222:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r223:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpa19747c3f9r224:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r226:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpa19747c3f9r227:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa19747c3f9r228:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (18597875479) (.sub (.v 0) (.v 1))) (.mul (18597875479) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (2483992511) (.v 3))) (.mul (17516007889) (.sub (.v 4) (.v 5)))) (.mul (-20000000000) (.v 6))) (.mul (-2505942659) (.sub (.v 7) (.v 5)))) (.mul (800480228) (.v 8))) (.mul (35010065150) (.v 6))) (.mul (750503256) (.v 9))) (.mul (1105549220) (.v 10))) (.mul (-9679871188) (.v 11))) (.mul (10) (.v 12))) (.mul (996805153) (.v 13))) (.mul (733194907) (.v 14))) (.mul (582177676) (.v 15))) (.k 0)
private noncomputable def lpa19747c3f9r229:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpa19747c3f9r230:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpa19747c3f9r231:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpa19747c3f9r232:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpa19747c3f9r233:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lpa19747c3f9r234:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def lpa19747c3f9r235:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpa19747c3f9r236:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpa19747c3f9r237:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r238:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpa19747c3f9r239:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpa19747c3f9r240:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpa19747c3f9r241:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpa19747c3f9r242:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpa19747c3f9r243:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpa19747c3f9r244:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpa19747c3f9r245:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpa19747c3f9r246:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpa19747c3f9r247:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpa19747c3f9r248:FQ.R:=.le (.mul (3) (.k 256)) (.v 14)
private noncomputable def lpa19747c3f9r249:FQ.R:=.le (.mul (6) (.k 256)) (.v 15)
private noncomputable def lpa19747c3f9r250:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r251:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def lpa19747c3f9r252:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpa19747c3f9r253:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpa19747c3f9r254:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa19747c3f9r255:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpa19747c3f9r256:FQ.R:=.le (.mul (0) (.k 256)) (.v 15)
private noncomputable def lpa19747c3f9r257:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa19747c3f9r258:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpa19747c3f9r259:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lpa19747c3f9r260:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpa19747c3f9r261:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lpa19747c3f9r262:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lpa19747c3f9r263:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpa19747c3f9r264:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa19747c3f9r265:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa19747c3f9r266:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def lpa19747c3f9r267:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lpa19747c3f9r268:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpa19747c3f9r269:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpa19747c3f9r270:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r271:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def lpa19747c3f9r272:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpa19747c3f9r273:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpa19747c3f9r274:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lpa19747c3f9r275:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lpa19747c3f9r276:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpa19747c3f9r277:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lpa19747c3f9r278:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpa19747c3f9r279:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lpa19747c3f9r280:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpa19747c3f9r281:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def lpa19747c3f9r282:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lpa19747c3f9r283:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lpa19747c3f9r284:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lpa19747c3f9r285:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpa19747c3f9r286:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def lpa19747c3f9r287:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpa19747c3f9r288:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpa19747c3f9r289:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lpa19747c3f9r290:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def lpa19747c3f9r291:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def lpa19747c3f9r292:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa19747c3f9r293:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lpa19747c3f9r294:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lpa19747c3f9r295:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpa19747c3f9r296:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpa19747c3f9r297:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def lpa19747c3f9r298:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpa19747c3f9r299:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpa19747c3f9r300:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpa19747c3f9r301:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpa19747c3f9r302:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpa19747c3f9r303:FQ.R:=.le (.add (.k 283) (.k 1)) (.v 9)
private noncomputable def lpa19747c3f9r304:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpa19747c3f9r305:FQ.R:=.le (.add (.k 352) (.k 1)) (.v 10)
private noncomputable def lpa19747c3f9r306:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpa19747c3f9r307:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def lpa19747c3f9r308:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpa19747c3f9r309:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpa19747c3f9r310:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa19747c3f9r311:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpa19747c3f9r312:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpa19747c3f9r313:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpa19747c3f9r314:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lpa19747c3f9r315:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpa19747c3f9r316:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lpa19747c3f9r317:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r318:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lpa19747c3f9r319:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpa19747c3f9r320:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lpa19747c3f9r321:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpa19747c3f9r322:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpa19747c3f9r323:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpa19747c3f9r324:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa19747c3f9r325:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r326:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lpa19747c3f9r327:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lpa19747c3f9r328:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa19747c3f9r329:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 170))
private noncomputable def lpa19747c3f9r330:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 42))
private noncomputable def lpa19747c3f9r331:FQ.R:=.le (.v 9) (.k 146)
private noncomputable def lpa19747c3f9r332:FQ.R:=.le (.mul (2) (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa19747c3f9r333:FQ.R:=.le (.add (.k 146) (.k 1)) (.v 9)
private noncomputable def lpa19747c3f9r334:FQ.R:=.le (.v 3) (.k 362)
private noncomputable def lpa19747c3f9r335:FQ.R:=.le (.add (.k 362) (.k 1)) (.v 3)
private noncomputable def lpa19747c3f9r336:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 171))
private noncomputable def lpa19747c3f9r337:FQ.R:=.le (.v 10) (.k 180)
private noncomputable def lpa19747c3f9r338:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 10)
private noncomputable def lpa19747c3f9r339:FQ.R:=.le (.mul (2) (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpa19747c3f9r340:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def lpa19747c3f9r341:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpa19747c3f9r342:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpa19747c3f9r343:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpa19747c3f9r344:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lpa19747c3f9r345:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def lpa19747c3f9r346:FQ.R:=.le (.v 17) (.mul (2) (.k 256))
private noncomputable def lpa19747c3f9r347:FQ.R:=.le (.v 17) (.mul (3) (.k 256))
private noncomputable def lpa19747c3f9r348:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def lpa19747c3f9r349:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 256))) (.v 14)
private noncomputable def lpa19747c3f9r350:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 17))) (.v 15)
@[reducible] private noncomputable def lpa19747c3f9c0:List FQ.C:=[⟨[lpa19747c3f9r0,lpa19747c3f9r1],[1,1]⟩,⟨[lpa19747c3f9r1,lpa19747c3f9r0],[1,1]⟩,⟨[lpa19747c3f9r2,lpa19747c3f9r3],[1,1]⟩]
private theorem lpa19747c3f9k0:FQ.allOk 1 lpa19747c3f9c0=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c1:List FQ.C:=[⟨[lpa19747c3f9r4,lpa19747c3f9r5,lpa19747c3f9r6],[4,1,1]⟩,⟨[lpa19747c3f9r4,lpa19747c3f9r5,lpa19747c3f9r7],[4,1,1]⟩,⟨[lpa19747c3f9r4,lpa19747c3f9r5,lpa19747c3f9r8],[4,1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r10,lpa19747c3f9r11],[2,1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r12,lpa19747c3f9r13],[2,1,1]⟩]
private theorem lpa19747c3f9k1:FQ.allOk 2 lpa19747c3f9c1=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c2:List FQ.C:=[⟨[lpa19747c3f9r14,lpa19747c3f9r15],[1,1]⟩,⟨[lpa19747c3f9r16,lpa19747c3f9r17],[1,1]⟩,⟨[lpa19747c3f9r18,lpa19747c3f9r19],[1,1]⟩,⟨[lpa19747c3f9r19,lpa19747c3f9r18],[1,1]⟩,⟨[lpa19747c3f9r20,lpa19747c3f9r21,lpa19747c3f9r13,lpa19747c3f9r22],[3,1,1,2]⟩]
private theorem lpa19747c3f9k2:FQ.allOk 3 lpa19747c3f9c2=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c3:List FQ.C:=[⟨[lpa19747c3f9r4,lpa19747c3f9r23,lpa19747c3f9r24,lpa19747c3f9r25,lpa19747c3f9r26,lpa19747c3f9r27],[8,-4,1,4,4,8]⟩]
private theorem lpa19747c3f9k3:FQ.allOk 5 lpa19747c3f9c3=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c4:List FQ.C:=[⟨[lpa19747c3f9r20,lpa19747c3f9r28,lpa19747c3f9r29,lpa19747c3f9r30,lpa19747c3f9r31,lpa19747c3f9r32,lpa19747c3f9r33],[10,12,-6,1,-6,2,10]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r34,lpa19747c3f9r35,lpa19747c3f9r36,lpa19747c3f9r37,lpa19747c3f9r38,lpa19747c3f9r39],[3,2,3,4,1,1,6]⟩,⟨[lpa19747c3f9r20,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r36,lpa19747c3f9r42,lpa19747c3f9r43,lpa19747c3f9r44],[5,3,3,4,1,6,3]⟩,⟨[lpa19747c3f9r20,lpa19747c3f9r40,lpa19747c3f9r45,lpa19747c3f9r46,lpa19747c3f9r47,lpa19747c3f9r48],[2,1,1,1,-3,1]⟩]
private theorem lpa19747c3f9k4:FQ.allOk 6 lpa19747c3f9c4=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c5:List FQ.C:=[⟨[lpa19747c3f9r9,lpa19747c3f9r49,lpa19747c3f9r36,lpa19747c3f9r50,lpa19747c3f9r51,lpa19747c3f9r52,lpa19747c3f9r53,lpa19747c3f9r54],[3,3,4,3,1,2,3,8]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r34,lpa19747c3f9r35,lpa19747c3f9r36,lpa19747c3f9r55,lpa19747c3f9r56,lpa19747c3f9r57,lpa19747c3f9r58],[3,3,5,6,1,-1,1,9]⟩,⟨[lpa19747c3f9r20,lpa19747c3f9r59,lpa19747c3f9r36,lpa19747c3f9r60,lpa19747c3f9r61,lpa19747c3f9r62,lpa19747c3f9r63,lpa19747c3f9r48],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpa19747c3f9k5:FQ.allOk 7 lpa19747c3f9c5=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c6:List FQ.C:=[⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r64,lpa19747c3f9r65,lpa19747c3f9r66,lpa19747c3f9r67,lpa19747c3f9r68,lpa19747c3f9r69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r64,lpa19747c3f9r65,lpa19747c3f9r66,lpa19747c3f9r67,lpa19747c3f9r70,lpa19747c3f9r69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r64,lpa19747c3f9r65,lpa19747c3f9r66,lpa19747c3f9r67,lpa19747c3f9r71,lpa19747c3f9r69],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r34,lpa19747c3f9r35,lpa19747c3f9r64,lpa19747c3f9r72,lpa19747c3f9r73,lpa19747c3f9r74,lpa19747c3f9r75,lpa19747c3f9r76],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r34,lpa19747c3f9r35,lpa19747c3f9r64,lpa19747c3f9r72,lpa19747c3f9r73,lpa19747c3f9r74,lpa19747c3f9r75,lpa19747c3f9r77],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r34,lpa19747c3f9r35,lpa19747c3f9r64,lpa19747c3f9r72,lpa19747c3f9r73,lpa19747c3f9r75,lpa19747c3f9r78,lpa19747c3f9r79],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r34,lpa19747c3f9r80,lpa19747c3f9r81,lpa19747c3f9r82,lpa19747c3f9r83,lpa19747c3f9r84,lpa19747c3f9r85],[12,8,4,4,12,8,-3,12]⟩,⟨[lpa19747c3f9r86,lpa19747c3f9r87,lpa19747c3f9r88,lpa19747c3f9r89,lpa19747c3f9r90,lpa19747c3f9r91,lpa19747c3f9r92,lpa19747c3f9r93,lpa19747c3f9r94],[3,3,1,10,1,5,3,28,98]⟩,⟨[lpa19747c3f9r86,lpa19747c3f9r87,lpa19747c3f9r88,lpa19747c3f9r89,lpa19747c3f9r90,lpa19747c3f9r91,lpa19747c3f9r95,lpa19747c3f9r96,lpa19747c3f9r94],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lpa19747c3f9r97,lpa19747c3f9r98,lpa19747c3f9r99,lpa19747c3f9r100,lpa19747c3f9r101,lpa19747c3f9r102,lpa19747c3f9r103,lpa19747c3f9r104],[12,36,24,-9,4,4,28,36]⟩]
private theorem lpa19747c3f9k6:FQ.allOk 8 lpa19747c3f9c6=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c7:List FQ.C:=[⟨[lpa19747c3f9r20,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r64,lpa19747c3f9r105,lpa19747c3f9r106,lpa19747c3f9r107,lpa19747c3f9r108,lpa19747c3f9r109,lpa19747c3f9r110],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r35,lpa19747c3f9r111,lpa19747c3f9r73,lpa19747c3f9r112,lpa19747c3f9r113,lpa19747c3f9r114,lpa19747c3f9r115,lpa19747c3f9r116],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r117,lpa19747c3f9r118,lpa19747c3f9r119,lpa19747c3f9r120,lpa19747c3f9r121,lpa19747c3f9r122,lpa19747c3f9r123,lpa19747c3f9r124],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r125,lpa19747c3f9r126,lpa19747c3f9r127,lpa19747c3f9r128,lpa19747c3f9r89,lpa19747c3f9r129,lpa19747c3f9r130,lpa19747c3f9r131,lpa19747c3f9r132],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lpa19747c3f9r20,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r133,lpa19747c3f9r83,lpa19747c3f9r134,lpa19747c3f9r135,lpa19747c3f9r136,lpa19747c3f9r62,lpa19747c3f9r137],[20,42,42,25,50,-10,15,1,5,2]⟩,⟨[lpa19747c3f9r20,lpa19747c3f9r40,lpa19747c3f9r41,lpa19747c3f9r133,lpa19747c3f9r138,lpa19747c3f9r139,lpa19747c3f9r135,lpa19747c3f9r136,lpa19747c3f9r140,lpa19747c3f9r141],[20,42,42,25,50,10,15,1,5,2]⟩]
private theorem lpa19747c3f9k7:FQ.allOk 9 lpa19747c3f9c7=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c8:List FQ.C:=[⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r142,lpa19747c3f9r143,lpa19747c3f9r144,lpa19747c3f9r145,lpa19747c3f9r146,lpa19747c3f9r147,lpa19747c3f9r148,lpa19747c3f9r149,lpa19747c3f9r150,lpa19747c3f9r151],[21,6,21,55,180,140,-30,3,49,3,19,12]⟩,⟨[lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r142,lpa19747c3f9r143,lpa19747c3f9r144,lpa19747c3f9r152,lpa19747c3f9r145,lpa19747c3f9r146,lpa19747c3f9r147,lpa19747c3f9r153,lpa19747c3f9r154,lpa19747c3f9r131],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpa19747c3f9k8:FQ.allOk 11 lpa19747c3f9c8=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c9:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r9,lpa19747c3f9r157,lpa19747c3f9r158,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r162,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r165,lpa19747c3f9r166,lpa19747c3f9r167,lpa19747c3f9r168],[1,800480228,13607938809,400,10,750503256,1105549220,15010063730,1500,15010063730,4989934770,-2483992111,996805153,733194907,582177676]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r9,lpa19747c3f9r157,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r162,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r165,lpa19747c3f9r166,lpa19747c3f9r167,lpa19747c3f9r169,lpa19747c3f9r170],[1,800480228,13607938809,400,750503256,1105549220,15010063730,1500,15010063730,4989934770,-2483992111,996805153,733194907,10,582177676]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r174,lpa19747c3f9r175,lpa19747c3f9r176,lpa19747c3f9r177,lpa19747c3f9r178,lpa19747c3f9r179,lpa19747c3f9r180],[12,9605762736,11961661836,223174500948,120,9006039072,13266590640,142472240960,11115360520,240000000000,48763861520,180120782760,52548023667,8798338884,6986132112]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r174,lpa19747c3f9r175,lpa19747c3f9r176,lpa19747c3f9r177,lpa19747c3f9r178,lpa19747c3f9r169,lpa19747c3f9r170],[12,9605762736,11961661836,8798338884,223174500948,9006039072,13266590640,142472240960,11115360520,240000000000,48763861520,180120782760,52548023667,120,6986132112]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r174,lpa19747c3f9r175,lpa19747c3f9r176,lpa19747c3f9r177,lpa19747c3f9r182,lpa19747c3f9r183],[12,9605762736,11961661836,8798338884,223174500948,120,9006039072,13266590640,142472240960,11115360520,240000000000,48763861520,180120782760,45561891555,6986132112]⟩]
private theorem lpa19747c3f9k9:FQ.allOk 15 lpa19747c3f9c9=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c10:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r185,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r188,lpa19747c3f9r189,lpa19747c3f9r190,lpa19747c3f9r191],[1,800480228,996805153,733194907,3752514780,1856052531,10,5648980139,14351018361,3752516280,32765980846,-9276505997,750503256,582177676,1896463804,4601901237]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r158,lpa19747c3f9r192,lpa19747c3f9r161,lpa19747c3f9r193,lpa19747c3f9r162,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r188,lpa19747c3f9r189,lpa19747c3f9r194],[1,800480228,996805153,733194907,3768402089,10,474115951,5653298549,1856052476,2840377351,4745477975,14326494287,-1099085431,276387305,582177676,12936070595]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r196,lpa19747c3f9r158,lpa19747c3f9r192,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r189,lpa19747c3f9r197],[4,3201920912,3987220612,2932779628,4583843572,77818471892,74654798796,22434275244,3002013024,40,3002013024,25597933580,55983896968,-8488018559,2328710704,4422196880]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r196,lpa19747c3f9r192,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r188,lpa19747c3f9r169,lpa19747c3f9r170],[4,3201920912,3987220612,2932779628,60966853792,147468072752,40382772976,5851036944,7424209904,1896463804,24492384360,109050259528,-17332412319,1105549220,40,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r193,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r185,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r188,lpa19747c3f9r189],[12,9605762736,11961661836,8798338884,158731468520,465161786544,166663450224,120,33166477920,23727436200,348938475000,11863717440,-59583092173,1896463804,3316647660,6986132112]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r193,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r185,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r188,lpa19747c3f9r169,lpa19747c3f9r170],[12,9605762736,11961661836,8798338884,158731468520,465161786544,166663450224,33166477920,23727436200,348938475000,11863717440,-59583092173,1896463804,3316647660,120,6986132112]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r201,lpa19747c3f9r94,lpa19747c3f9r189],[4,3201920912,3987220612,2932779628,8664192908,30020130680,40,64989936040,30020130460,74996644960,-32490702881,1000671008,25597933580,80000001160,76339150132,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r201,lpa19747c3f9r94,lpa19747c3f9r169,lpa19747c3f9r170],[4,3201920912,3987220612,2932779628,8664192908,30020130680,64989936040,30020130460,74996644960,-32490702881,1000671008,25597933580,80000001160,76339150132,40,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r163,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r201,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189],[4,3201920912,3987220612,2932779628,18670901828,40,4422196880,30020130460,-32490702881,1000671008,80000001160,81288825252,64989936040,44976514500,129979872300,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r160,lpa19747c3f9r163,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r201,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r169,lpa19747c3f9r170],[4,3201920912,3987220612,2932779628,18670901828,4422196880,30020130460,-32490702881,1000671008,80000001160,81288825252,64989936040,44976514500,129979872300,40,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r205,lpa19747c3f9r206,lpa19747c3f9r189,lpa19747c3f9r207],[12,9605762736,11961661836,8798338884,91165845268,193036572642,120,90060391380,47241140456,261409607132,-52482172893,76793800740,34325393534,4503019536,6986132112,113680982428]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r189,lpa19747c3f9r208],[4,3201920912,3987220612,2932779628,158711164628,83660852188,440,40,15010065120,30020130460,53640707628,110020131400,-17494057631,25597933580,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r189,lpa19747c3f9r209],[4,3201920912,3987220612,2932779628,71850543174,40,15010065120,4422196880,440,53640707628,30020130680,23159509506,26820361414,-17494057631,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r205,lpa19747c3f9r189,lpa19747c3f9r210],[4,3201920912,3987220612,2932779628,101870673414,7505033000,40,30020130460,53640707628,53179640186,11810295854,-17494057631,25597933580,22515097680,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r189,lpa19747c3f9r211],[4,3201920912,3987220612,2932779628,76853898214,40,10006710080,4422196880,440,53640707628,30020130680,23159509506,26820361414,-17494057631,2328710704,250167752]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r189,lpa19747c3f9r212],[4,3201920912,3987220612,2932779628,76853898214,40,5003355040,4422196880,440,53640707628,30020130680,23159509506,36827071494,-17494057631,2328710704,125083876]⟩]
private theorem lpa19747c3f9k10:FQ.allOk 16 lpa19747c3f9c10=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c11:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r206,lpa19747c3f9r169,lpa19747c3f9r170],[4,3201920912,3987220612,2932779628,49335445494,15010065120,30020130020,53640707628,440,68189704866,41830426534,-17494057631,25597933140,1501006512,40,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r215,lpa19747c3f9r207],[40,32019209120,39872206120,29327796280,916311148585,400,156503008375,300201304600,327588463840,-174940576310,255979335800,9657660627,1051871042180,23287107040,5352404493,343253863740]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r208],[4,3201920912,3987220612,2932779628,48691033668,40,15010065120,440,30020130460,4949673960,110020131400,-17494057631,25597933580,136379410612,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r209],[4,3201920912,3987220612,2932779628,15010066280,53640707628,30020130680,40,15010065120,30020130460,49979870920,-17494057631,25597933580,6399538532,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r210],[4,3201920912,3987220612,2932779628,11257550000,38630642508,45030195800,40,30020130460,49979870920,-17494057631,25597933580,750503256,21409603652,2328710704,750503256]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r211],[4,3201920912,3987220612,2932779628,20013421320,53640707628,30020130680,40,10006710080,30020130460,49979870920,-17494057631,25597933580,6399538532,2328710704,250167752]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r189,lpa19747c3f9r212],[4,3201920912,3987220612,2932779628,30020131400,13613881628,53640707628,30020130680,40,5003355040,30020130460,59986581000,-17494057631,25597933580,2328710704,125083876]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r216,lpa19747c3f9r207],[40,32019209120,39872206120,29327796280,702214968865,400,477647277955,300201304600,113492284120,-174940576310,255979335800,9657660627,1373015311760,23287107040,5352404493,343253863740]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r189,lpa19747c3f9r208],[4,3201920912,3987220612,2932779628,105070457000,83660852188,53640707628,440,40,15010065120,30020130460,110020131400,-17494057631,25597933580,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r209],[4,3201920912,3987220612,2932779628,68650773908,30020130680,40,15010065120,30020130460,53640707628,49979870920,-17494057631,25597933580,6399538532,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r210],[4,3201920912,3987220612,2932779628,38630642508,45030195800,40,30020130460,38722320920,11257550000,-17494057631,25597933580,750503256,43924703652,2328710704,750503256]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r211],[4,3201920912,3987220612,2932779628,73654128948,30020130680,40,10006710080,30020130460,53640707628,49979870920,-17494057631,25597933580,6399538532,2328710704,250167752]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r217],[4,3201920912,3987220612,2932779628,11257550000,38630642508,45030195800,40,30020130460,49979870920,-17494057631,25597933580,750503256,21409603652,2328710704,750503256]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r218,lpa19747c3f9r207],[260,208124859280,259169339780,190630675820,4443968196530,2600,3171612362870,1951308479900,630651756920,-1137113746015,1663865682700,65450996322,9138695706160,151366195760,5352404493,2177626069380]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r219,lpa19747c3f9r207],[560,448268927680,558210885680,410589147920,9563389339460,5600,6740585936300,4202818264400,1588891977680,-2449168068340,3583710701200,145912057764,19222214364640,326019498560,5352404493,4591457912640]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r169,lpa19747c3f9r170],[36,28817288208,35884985508,26395016652,128158909102,344909420880,382022270498,270181174140,272947533852,-152416323899,1006038956,230381402220,12000000174,1167052358148,360,20958396336]⟩]
private theorem lpa19747c3f9k11:FQ.allOk 16 lpa19747c3f9c11=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c12:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r215],[8,6403841824,7974441224,5865559256,32758846384,80,8844393760,-34988115262,2750503285,325030170780,85030195940,120080521840,133671996625,280080524160,4657421408,251509739]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r216],[4,3201920912,3987220612,2932779628,11349228412,40,4422196880,-17494057631,1249496773,159999988000,40000000580,60040260920,66207223965,135010067300,2328710704,251509739]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r217],[8,6403841824,7974441224,5865559256,22698456824,80,8844393760,-34988115262,2750503285,319999976000,74969806380,120080521840,133671996625,264989939820,4657421408,251509739]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r218],[24,19211525472,23923323672,17596677768,63065175692,240,26533181280,-104964345786,7496980638,959999928000,234969808700,360241565520,392213149010,800000014240,13972264224,251509739]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r219],[56,44826892768,55821088568,41058914792,158889197768,560,61910756320,-244916806834,17995974300,2239999832000,549939618560,840563652880,929416232900,1880080552640,32601949856,251509739]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r169,lpa19747c3f9r170],[36,28817288208,35884985508,26395016652,71961887028,39799771920,-152416323899,1006038956,12000000174,1439999892000,344909420880,540362348280,654969804350,1200000021360,360,20958396336]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r205,lpa19747c3f9r221,lpa19747c3f9r189],[4,3201920912,3987220612,2932779628,46135676228,23620591708,7505033000,40,30020130460,53640707628,64989936040,-17494057631,25597933580,22515097680,1501006512,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r105,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r205,lpa19747c3f9r221,lpa19747c3f9r169,lpa19747c3f9r170],[4,3201920912,3987220612,2932779628,46135676228,23620591708,7505033000,30020130460,53640707628,64989936040,-17494057631,25597933580,22515097680,1501006512,40,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r215,lpa19747c3f9r207],[80,64038418240,79744412240,58655592560,507895136545,2145628313920,800,600402609200,1041483352760,-349881152620,511958671600,9657660627,1524282446740,46574214080,20362469613,976237546290]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r223,lpa19747c3f9r209],[4,3201920912,3987220612,2932779628,48691033668,40,40000000580,6319032472,30020130460,28650772168,-17494057631,25597933580,131349215832,2328710704,1249496773,251509739]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r189,lpa19747c3f9r210],[44,35221130032,43859426732,32260575908,412776803560,124735922708,545017588548,330221437480,440,330221435060,669859101080,-192434633941,281577269380,4503019536,25615817744,12008052096]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r216,lpa19747c3f9r207],[80,64038418240,79744412240,58655592560,1839024665945,800,713853040235,600402609200,226984568240,-349881152620,511958671600,9657660627,2746030623520,46574214080,20362469613,976237546290]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r208],[4,3201920912,3987220612,2932779628,48691033228,440,40,15010065120,30020130460,4949674400,110020131400,-17494057631,25597933580,136379410612,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r209],[4,3201920912,3987220612,2932779628,18670902988,30020130680,40,15010065120,30020130460,34969804640,49979870920,-17494057631,25597933580,106359280372,2328710704,1501006512]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r210],[44,35221130032,43859426732,32260575908,545017588548,73139139960,440,257082297520,330221435060,669859101080,-192434633941,281577269380,4503019536,1214982279452,25615817744,12008052096]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r211],[4,3201920912,3987220612,2932779628,53640707628,53681080,40,10006710080,29966449600,30020130460,49979870920,-17494057631,25597933580,106359280372,2328710704,250167752]⟩]
private theorem lpa19747c3f9k12:FQ.allOk 16 lpa19747c3f9c12=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c13:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r217],[44,35221130032,43859426732,32260575908,545017588548,73139139960,440,257082297520,330221435060,669859101080,-192434633941,281577269380,4503019536,1214982279452,25615817744,12008052096]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r218,lpa19747c3f9r207],[500,400240114000,498402576500,366597453500,11264826379010,5000,4588846936550,3752516307500,1011404159240,-2186757203875,3199741697500,65450996322,17977190181520,291088838000,20362469613,6050578490280]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r223,lpa19747c3f9r209],[4,3201920912,3987220612,2932779628,48691033668,40,19959739080,34969804640,30020130460,40080523000,-17494057631,25597933580,111308954332,2328710704,247483698,1253522814]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r219,lpa19747c3f9r207],[1040,832499437120,1036677359120,762522703280,23805508309220,10400,8974652478860,7805233919600,2950799387120,-4548454984060,6655462730800,145912057764,35698398105760,605464783040,20362469613,12487463405640]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r169,lpa19747c3f9r170],[60,48028813680,59808309180,43991694420,240264848890,854849038860,450301960200,450301956900,654647713910,-227360539445,7010065004,383969003700,12000000174,1505087257200,600,34930660560]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r215],[12,9605762736,11961661836,8798338884,104148335276,120,13266590640,-52482172893,2750503285,515050289020,237565425310,180120782760,138621671025,530140917640,6986132112,1752516251]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r216],[8,6403841824,7974441224,5865559256,22698456824,80,8844393760,-34988115262,1249496773,319999976000,117484904350,120080521840,101177028605,295010070060,4657421408,1752516251]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r217],[12,9605762736,11961661836,8798338884,34047685236,120,13266590640,-52482172893,2750503285,479999964000,167464775270,180120782760,138621671025,424989942580,6986132112,1752516251]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r218],[48,38423050944,47846647344,35193355536,101140415924,480,53066362560,-209928691572,7496980638,1919999856000,669859101080,720483131040,572011846610,1699959770320,27944528448,1752516251]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r219],[104,83249943712,103667735912,76252270328,295079938712,1040,114977118880,-454845498406,17995974300,4159999688000,1509778594040,1561046783920,1289013628100,3800080585760,60546478304,1752516251]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r169,lpa19747c3f9r170],[60,48028813680,59808309180,43991694420,40063523940,66332953200,-227360539445,7010065004,12000000174,2359936296060,854849038860,900603913800,1104949674110,2160000037920,600,34930660560]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r215,lpa19747c3f9r207],[20,16009604560,19936103060,14663898140,58565354695,600791482660,200,150100652300,228178636100,-87470288155,127989667900,3219220209,429358914820,11643553520,4285812351,268203538140]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r189,lpa19747c3f9r210],[20,16009604560,19936103060,14663898140,198883368640,118102958540,268203538140,150100653400,200,150100652300,324949680200,-87470288155,127989667900,2251509768,11643553520,5253522792]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r216,lpa19747c3f9r207],[20,16009604560,19936103060,14663898140,487924343315,200,198583386365,150100652300,56746142060,-87470288155,127989667900,3219220209,686507655880,11643553520,4285812351,268203538140]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r186,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r217],[20,16009604560,19936103060,14663898140,142137226580,150100653400,200,150100652300,126066311560,324949680200,-87470288155,127989667900,2251509768,531796401860,11643553520,5253522792]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r218,lpa19747c3f9r207],[380,304182486640,378785958140,278614064660,9163417214210,3800,3880229649710,2851912393700,821027958080,-1661935474945,2431803690100,65450996322,13557942943840,221227516880,12857437053,5095867224660]⟩]
private theorem lpa19747c3f9k13:FQ.allOk 16 lpa19747c3f9c13=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c14:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r164,lpa19747c3f9r187,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r189,lpa19747c3f9r219,lpa19747c3f9r207],[800,640384182400,797444122400,586555925600,19602689979620,8000,7857619207580,6004026092000,2269845682400,-3498811526200,5119586716000,145912057764,27460306235200,465742140800,12857437053,10728141525600]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r169,lpa19747c3f9r170],[24,19211525472,23923323672,17596677768,122105939933,389939616240,58014844147,180120782760,381965025468,-94944215836,2004025990,153587601480,6000000087,578034902532,240,13972264224]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r215],[4,3201920912,3987220612,2932779628,27381436332,40,4422196880,-17494057631,1100201314,168016091960,81022143960,60040260920,54458733530,184048314640,2328710704,400805198]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r216],[12,9605762736,11961661836,8798338884,34047685236,120,13266590640,-52482172893,2498993546,479999964000,194969808120,180120782760,167384252570,480000008280,6986132112,2004025990]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r217],[4,3201920912,3987220612,2932779628,11349228412,40,4422196880,-17494057631,1100201314,159999988000,64989936040,60040260920,54458733530,160000002760,2328710704,400805198]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r218],[36,28817288208,35884985508,26395016652,82102795808,360,39799771920,-157446518679,7496980638,1439999892000,564869164460,540362348280,482112497810,1399919505040,20958396336,1002012995]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r189,lpa19747c3f9r219],[16,12807683648,15948882448,11731118512,45396913648,160,17688787520,-69976230524,3599194860,639999952000,259959744160,240161043680,221842986100,640000011040,9314842816,200402599]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r160,lpa19747c3f9r187,lpa19747c3f9r198,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r169,lpa19747c3f9r170],[24,19211525472,23923323672,17596677768,7974590772,26533181280,-94944215836,2004025990,6000000087,959999928000,389939616240,360241565520,439979869615,960000016560,240,13972264224]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r196,lpa19747c3f9r158,lpa19747c3f9r192,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r225,lpa19747c3f9r188,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,60966853792,147468072752,40382772976,5851036944,7424209904,40,1896463804,24492384360,109050259528,-17332412319,1105549220,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r193,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r185,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r188,lpa19747c3f9r226],[12,9605762736,11961661836,8798338884,158731468520,465161786544,166663450224,120,33166477920,23727436200,348938475000,11863717440,-59583092173,1896463804,3316647660,6986132112]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r201,lpa19747c3f9r94,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,8664192908,30020130680,40,64989936040,30020130460,74996644960,-32490702881,1000671008,25597933580,80000001160,76339150132,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r163,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r201,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,18670901828,40,4422196880,30020130460,-32490702881,1000671008,80000001160,81288825252,64989936040,44976514500,129979872300,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r225,lpa19747c3f9r200,lpa19747c3f9r206,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,49335445494,40,15010065120,30020130020,53640707628,440,68189704866,41830426534,-17494057631,25597933140,1501006512,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r226],[36,28817288208,35884985508,26395016652,128158909102,360,344909420880,382022270498,270181174140,272947533852,-152416323899,1006038956,230381402220,12000000174,1167052358148,20958396336]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[36,28817288208,35884985508,26395016652,71961887028,360,39799771920,-152416323899,1006038956,12000000174,1439999892000,344909420880,540362348280,654969804350,1200000021360,20958396336]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r225,lpa19747c3f9r200,lpa19747c3f9r205,lpa19747c3f9r221,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,46135676228,23620591708,7505033000,40,30020130460,53640707628,64989936040,-17494057631,25597933580,22515097680,1501006512,2328710704]⟩]
private theorem lpa19747c3f9k14:FQ.allOk 16 lpa19747c3f9c14=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c15:List FQ.C:=[⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r226],[60,48028813680,59808309180,43991694420,240264848890,600,854849038860,450301960200,450301956900,654647713910,-227360539445,7010065004,383969003700,12000000174,1505087257200,34930660560]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[60,48028813680,59808309180,43991694420,40063523940,600,66332953200,-227360539445,7010065004,12000000174,2359936296060,854849038860,900603913800,1104949674110,2160000037920,34930660560]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r226],[24,19211525472,23923323672,17596677768,122105939933,240,389939616240,58014844147,180120782760,381965025468,-94944215836,2004025990,153587601480,6000000087,578034902532,13972264224]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r225,lpa19747c3f9r198,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[24,19211525472,23923323672,17596677768,7974590772,240,26533181280,-94944215836,2004025990,6000000087,959999928000,389939616240,360241565520,439979869615,960000016560,13972264224]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r192,lpa19747c3f9r193,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r227,lpa19747c3f9r188,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,23903485440,16987351800,40,1896463804,7424209904,16479287536,13356069504,42740433056,66309826472,17332412319,1105549220,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r185,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r188,lpa19747c3f9r226],[12,9605762736,11961661836,8798338884,142148229560,398828830704,166663450224,16583238960,120,73477153080,282605519160,45030195360,59583092173,1896463804,3316647660,6986132112]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r201,lpa19747c3f9r94,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,8664192908,30020130680,40,64989936040,30020130460,74996644960,32490702881,1000671008,25597933580,80000001160,76339150132,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r163,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r201,lpa19747c3f9r202,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,18670901828,40,4422196880,81288825252,70664543086,32490702881,1000671008,80000001160,64989936040,4332101874,89335459674,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r163,lpa19747c3f9r164,lpa19747c3f9r186,lpa19747c3f9r227,lpa19747c3f9r200,lpa19747c3f9r206,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,49335445494,40,15010065120,30020130020,53640707628,440,68189704866,41830426534,17494057631,25597933140,1501006512,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r214,lpa19747c3f9r94,lpa19747c3f9r226],[36,28817288208,35884985508,26395016652,128158909102,360,344909420880,382022270498,270181174140,272947533852,152416323899,1006038956,230381402220,12000000174,1167052358148,20958396336]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r214,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[36,28817288208,35884985508,26395016652,71961887028,360,39799771920,152416323899,1006038956,12000000174,1439999892000,344909420880,540362348280,654969804350,1200000021360,20958396336]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r164,lpa19747c3f9r227,lpa19747c3f9r200,lpa19747c3f9r205,lpa19747c3f9r221,lpa19747c3f9r226],[4,3201920912,3987220612,2932779628,46135676228,23620591708,7505033000,40,30020130460,53640707628,64989936040,17494057631,25597933580,22515097680,1501006512,2328710704]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r222,lpa19747c3f9r94,lpa19747c3f9r226],[60,48028813680,59808309180,43991694420,240264848890,600,854849038860,450301960200,450301956900,654647713910,227360539445,7010065004,383969003700,12000000174,1505087257200,34930660560]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r195,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r222,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[60,48028813680,59808309180,43991694420,40063523940,600,66332953200,227360539445,7010065004,12000000174,2359936296060,854849038860,900603913800,1104949674110,2160000037920,34930660560]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r105,lpa19747c3f9r158,lpa19747c3f9r199,lpa19747c3f9r213,lpa19747c3f9r172,lpa19747c3f9r175,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r200,lpa19747c3f9r224,lpa19747c3f9r94,lpa19747c3f9r226],[24,19211525472,23923323672,17596677768,122105939933,240,389939616240,58014844147,180120782760,381965025468,94944215836,2004025990,153587601480,6000000087,578034902532,13972264224]⟩,⟨[lpa19747c3f9r155,lpa19747c3f9r156,lpa19747c3f9r171,lpa19747c3f9r181,lpa19747c3f9r9,lpa19747c3f9r158,lpa19747c3f9r160,lpa19747c3f9r227,lpa19747c3f9r198,lpa19747c3f9r224,lpa19747c3f9r63,lpa19747c3f9r202,lpa19747c3f9r220,lpa19747c3f9r203,lpa19747c3f9r204,lpa19747c3f9r226],[24,19211525472,23923323672,17596677768,7974590772,240,26533181280,94944215836,2004025990,6000000087,959999928000,389939616240,360241565520,439979869615,960000016560,13972264224]⟩]
private theorem lpa19747c3f9k15:FQ.allOk 16 lpa19747c3f9c15=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c16:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r157,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r230,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r232,lpa19747c3f9r233],[1,996805153,733194907,22701647074,9270938800,4458239305,177231955,177231955,10,750503256,1105549220,15010065230,800480228,21495203410,15010065150,15187297185,582177676]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r230,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r232,lpa19747c3f9r168,lpa19747c3f9r234],[12,11961661836,183254978788,39919436720,19959740680,19959740680,120,9006039072,13266590640,180120782760,9605762736,293608355360,180120781800,2527892807,200080523440,8798338884,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r232,lpa19747c3f9r235,lpa19747c3f9r236,lpa19747c3f9r234],[12,11961661836,8798338884,183254978788,39919436720,19959740680,19959740680,120,9006039072,13266590640,180120782760,180120781800,2527892807,200080523440,293608355360,-9605762736,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r232,lpa19747c3f9r237,lpa19747c3f9r238,lpa19747c3f9r234],[12,11961661836,8798338884,183254978788,39919436720,19959740680,19959740680,120,9006039072,13266590640,180120782760,180120781800,2527892807,200080523440,-290406434448,3201920912,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r232,lpa19747c3f9r239,lpa19747c3f9r240,lpa19747c3f9r234],[12,11961661836,8798338884,183254978788,39919436720,19959740680,19959740680,120,9006039072,13266590640,180120782760,180120781800,2527892807,200080523440,284002592624,9605762736,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r230,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r241,lpa19747c3f9r242,lpa19747c3f9r225,lpa19747c3f9r167,lpa19747c3f9r234],[12,8798338884,409868683508,19959740680,19959740680,120,9006039072,13266590640,153587601480,9605762736,27075213920,246573399800,133627905440,66452618000,2527892807,11961661836,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r243,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r245,lpa19747c3f9r246,lpa19747c3f9r247,lpa19747c3f9r248,lpa19747c3f9r249],[6,4802881368,13266612960,120044519424,7451977533,7451977533,60,4503019536,6633295320,38396900370,76793777940,2527892807,61643361350,58079227128,5980830918,4399169442,3493066056]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r246,lpa19747c3f9r250,lpa19747c3f9r251,lpa19747c3f9r252,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r253],[12,9605762736,11961661836,8798338884,163295283708,19959740680,19959740680,120,9006039072,13266590640,116158454256,2527892807,6986132112,380201305240,400161001280,180120782760,180120781800]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r246,lpa19747c3f9r250,lpa19747c3f9r251,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r254],[12,9605762736,11961661836,8798338884,380201305240,163295283708,19959740680,19959740680,120,9006039072,13266590640,116158454256,2527892807,6986132112,400161001280,180120782760,200080523440]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r246,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r257,lpa19747c3f9r220,lpa19747c3f9r94,lpa19747c3f9r258],[12,9605762736,11961661836,380201305240,163295283708,19959740680,19959740680,120,9006039072,116158454256,2527892807,8798338884,6986132112,200080523440,180120782760,400161001280,13266590640]⟩]
private theorem lpa19747c3f9k16:FQ.allOk 16 lpa19747c3f9c16=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c17:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r230,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r260,lpa19747c3f9r261,lpa19747c3f9r233],[4,3987220612,2932779628,20024171112,54431746036,19991948456,19991948456,40,3002013024,4422196880,60008053144,40016104688,3201920912,44514645536,40016089488,5183271013,40016104688,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r230,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r261,lpa19747c3f9r168,lpa19747c3f9r234],[4,3987220612,20024171112,54431746036,19991948456,19991948456,40,3002013024,4422196880,60008053144,40016104688,3201920912,44514645536,40016089488,7511981717,40016104688,2932779628,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r261,lpa19747c3f9r235,lpa19747c3f9r236,lpa19747c3f9r234],[4,3987220612,2932779628,20024171112,54431746036,19991948456,19991948456,40,3002013024,4422196880,60008053144,40016104688,40016089488,7511981717,40016104688,44514645536,-3201920912,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r261,lpa19747c3f9r237,lpa19747c3f9r238,lpa19747c3f9r234],[12,11961661836,8798338884,60072513336,163295238108,59975845368,59975845368,120,9006039072,13266590640,180024159432,120048314064,120048268464,22535945151,120048314064,-130342015696,3201920912,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r187,lpa19747c3f9r261,lpa19747c3f9r239,lpa19747c3f9r240,lpa19747c3f9r234],[4,3987220612,2932779628,20024171112,54431746036,19991948456,19991948456,40,3002013024,4422196880,60008053144,40016104688,40016089488,7511981717,40016104688,41312724624,3201920912,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r259,lpa19747c3f9r230,lpa19747c3f9r231,lpa19747c3f9r241,lpa19747c3f9r242,lpa19747c3f9r263,lpa19747c3f9r227,lpa19747c3f9r234],[4,3987220612,2932779628,96137245060,39251228280,40,3002013024,4422196880,42189828088,3002013024,3201920912,75556918608,35517563840,12514644984,55983896968,8488018559,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r259,lpa19747c3f9r230,lpa19747c3f9r231,lpa19747c3f9r241,lpa19747c3f9r242,lpa19747c3f9r263,lpa19747c3f9r264,lpa19747c3f9r234],[4,3987220612,2932779628,96137245060,39251228280,40,3002013024,4422196880,42189828088,3002013024,3201920912,75556918608,35517563840,12514644984,55983896968,8488018559,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r259,lpa19747c3f9r230,lpa19747c3f9r231,lpa19747c3f9r241,lpa19747c3f9r242,lpa19747c3f9r263,lpa19747c3f9r265,lpa19747c3f9r234],[4,3987220612,2932779628,96137245060,39251228280,40,3002013024,4422196880,42189828088,3002013024,3201920912,75556918608,35517563840,12514644984,55983896968,8488018559,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r167,lpa19747c3f9r266,lpa19747c3f9r267,lpa19747c3f9r268,lpa19747c3f9r251],[6,4802881368,91627489394,19959718360,7451977533,7451977533,60,4503019536,6633295320,90060391380,142001296312,90060390900,2527892807,5980830918,4399169442,50020130860,50020130860,3493066056]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r269,lpa19747c3f9r168,lpa19747c3f9r267,lpa19747c3f9r270,lpa19747c3f9r256],[6,4802881368,91627489394,19959718360,7451977533,7451977533,60,4503019536,6633295320,90060391380,142001296312,90060390900,2527892807,5980830918,4399169442,50020130860,50020130860,3493066056]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r9,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r173,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r246,lpa19747c3f9r269,lpa19747c3f9r271,lpa19747c3f9r267,lpa19747c3f9r272,lpa19747c3f9r256],[6,4802881368,91627489394,19959718360,7451977533,7451977533,60,4503019536,6633295320,90060391380,90060390900,2527892807,58079227128,5980830918,4399169442,50020130860,50020130860,3493066056]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r173,lpa19747c3f9r243,lpa19747c3f9r230,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r245,lpa19747c3f9r273,lpa19747c3f9r274,lpa19747c3f9r235,lpa19747c3f9r275,lpa19747c3f9r267],[6,112628346672,7451977533,7451977533,60,4503019536,6633295320,28098958464,24347421138,4802881368,90060390900,2527892807,40960575638,5980830918,4399169442,16188184128,3493066056,17366132472]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r35,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r276,lpa19747c3f9r277,lpa19747c3f9r225,lpa19747c3f9r167,lpa19747c3f9r234],[12,9605762736,8798338884,395124140502,134431762516,134431762516,120,9006039072,13266590640,291708035154,157276272638,198394091020,180120781800,186139792870,-157276272638,59763903725,11961661836,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r278,lpa19747c3f9r169,lpa19747c3f9r277,lpa19747c3f9r250,lpa19747c3f9r251,lpa19747c3f9r94,lpa19747c3f9r258,lpa19747c3f9r279,lpa19747c3f9r123,lpa19747c3f9r280],[24,19211525472,23923323672,17596677768,148783003832,148783003832,240,18012078144,360241565520,276707660840,-254512284676,41467976165,13972264224,364867912672,26533181280,254512284676,72078282740,360241563600]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r278,lpa19747c3f9r169,lpa19747c3f9r277,lpa19747c3f9r250,lpa19747c3f9r251,lpa19747c3f9r94,lpa19747c3f9r279,lpa19747c3f9r281,lpa19747c3f9r282],[18,14408644104,17942492754,13197508326,275708918800,334761758622,180,12403509388,259125681940,73832508356,-124035094870,47813261783,10479198168,719999946000,129562840970,280186881130,1105549220]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r160,lpa19747c3f9r262,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r250,lpa19747c3f9r251,lpa19747c3f9r63,lpa19747c3f9r283,lpa19747c3f9r220,lpa19747c3f9r254],[4,3201920912,3987220612,2932779628,204371374556,40,4422196880,3002013024,223042276384,55983896968,150687278688,-8488018559,2328710704,-63042288384,52981883944,60040260920,160000002760]⟩]
private theorem lpa19747c3f9k17:FQ.allOk 17 lpa19747c3f9c17=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c18:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r284,lpa19747c3f9r277,lpa19747c3f9r285,lpa19747c3f9r167,lpa19747c3f9r266,lpa19747c3f9r286],[4,3201920912,20024171112,54431746036,39983896912,40,3002013024,4422196880,32207776,20024156232,41312724624,60008037944,19991948456,-40016104688,7511981717,3987220612,2932779628,2328710704]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r287,lpa19747c3f9r40,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r284,lpa19747c3f9r277,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r288,lpa19747c3f9r289],[4,3201920912,3987220612,51136450648,37195750958,40,3002013024,4422196880,196785197332,85608486084,169693238374,18597875479,-104206361563,23908064180,2932779628,2328710704,129774586727,68372475806]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r257,lpa19747c3f9r220,lpa19747c3f9r94,lpa19747c3f9r290],[4,3201920912,3987220612,160000002880,74391501916,40,3002013024,4422196880,19959740680,78638966112,-2483992511,2932779628,2328710704,99959742280,60040260920,159999988000,19959740680]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r169,lpa19747c3f9r277,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r220,lpa19747c3f9r94,lpa19747c3f9r291],[4,3201920912,3987220612,60040260600,14415656548,19991948456,19991948456,40,3002013024,4422196880,41312724624,-40016104688,7511981717,2932779628,2328710704,60040260920,80032194176,40016104688]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r287,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r160,lpa19747c3f9r262,lpa19747c3f9r169,lpa19747c3f9r277,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r220,lpa19747c3f9r292],[4,3201920912,3987220612,367138903496,340779623964,71652785772,161054353688,161054353688,40,4422196880,3002013024,385457666320,-212088575536,72039158285,2932779628,2328710704,60040260920,215090588560]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r257,lpa19747c3f9r220,lpa19747c3f9r63,lpa19747c3f9r283],[4,3201920912,3987220612,234391504796,40,3002013024,4422196880,160000002880,19959740680,78638966112,-2483992511,2932779628,2328710704,99959742280,60040260920,-14880,19959740680]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r173,lpa19747c3f9r169,lpa19747c3f9r277,lpa19747c3f9r255,lpa19747c3f9r168,lpa19747c3f9r256,lpa19747c3f9r293,lpa19747c3f9r258,lpa19747c3f9r279],[4,3201920912,3987220612,60040260600,14415656548,19991948456,19991948456,40,3002013024,80032194176,41312724624,-40016104688,7511981717,2932779628,2328710704,19991933256,4422196880,40016104688]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r298,lpa19747c3f9r299,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220],[420,336201695760,307941860940,4200,100253010204,5007088512008,16196310332808,16429812516544,-2610908807223,418658164260,214958357316,244514623920,12486360671792,395502756864,16440498474824,16799998740000,4945649337168]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r300,lpa19747c3f9r301],[4,3201920912,2932779628,40,1896463804,67464470504,7424209904,53567904560,8074100087,3987220612,1105549220,2328710704,45191841112,92535517496,48984768720,101626049624,136131957056]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r297,lpa19747c3f9r302,lpa19747c3f9r303,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r301],[12,9605762736,8798338884,120,200080522480,19959740680,59879222040,156077935616,-7451977533,11961661836,6986132112,13266590640,9006039072,180120782760,279919441520,153587601480,363375806188]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r297,lpa19747c3f9r298,lpa19747c3f9r302,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r1],[12,9605762736,8798338884,120,9006039072,52981883944,167951690904,240134300288,-25464055677,11961661836,6986132112,242108704816,13266590640,404217409432,479999964000,153587601480,214958357316]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r297,lpa19747c3f9r302,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r304,lpa19747c3f9r301],[12,9605762736,8798338884,120,200080522480,19959740680,59879222040,156077935616,-7451977533,11961661836,6986132112,13266590640,180120782760,279919441520,153587601480,9006039072,363375806188]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r297,lpa19747c3f9r298,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r305,lpa19747c3f9r1],[12,9605762736,8798338884,120,9006039072,52981883944,167951690904,240134300288,-25464055677,11961661836,6986132112,242108704816,404217409432,479999964000,180120782760,13266590640,214958357316]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r297,lpa19747c3f9r303,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r305,lpa19747c3f9r301],[12,9605762736,8798338884,120,200080522480,19959740680,59879222040,156077935616,-7451977533,11961661836,6986132112,9006039072,180120782760,279919441520,180120782760,13266590640,363375806188]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r306,lpa19747c3f9r307,lpa19747c3f9r308],[203,162497486284,148838566121,2030,565806431740,4570564846295,1523521620845,5012057092854,1269817805578,202351446059,191543037821,118182068228,3549434544705,1131612863480,604997308593,541745659624,17771694668805]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r309,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r310,lpa19747c3f9r220,lpa19747c3f9r311],[1,800480228,733194907,56160505217,10,474115951,96160502217,1856052476,22665474771,104053875224,-26313318442,996805153,276387305,582177676,33963435049,12246192180,87920861449]⟩]
private theorem lpa19747c3f9k18:FQ.allOk 17 lpa19747c3f9c18=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c19:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r310,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r306,lpa19747c3f9r308],[64,51230734592,46924474048,640,121005319948,1711839086772,209449257548,1038410271128,197182025705,63795529792,17688787520,37259371264,541745659624,848160721228,783756299520,90661899084,2623297683908]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r309,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r310,lpa19747c3f9r220,lpa19747c3f9r312,lpa19747c3f9r311],[4,3201920912,2932779628,317568747264,40,477568735264,5527746100,121005319948,533796256744,-144604897701,3987220612,1105549220,2328710704,169990088668,48984768720,1896463804,524261651960]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r310,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r308],[4,3201920912,2932779628,112656311616,68667486552,40,1896463804,7424209904,53567904560,8074100087,3987220612,1105549220,2328710704,45191841112,159999988000,48984768720,101626049624]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r278,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r309,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r94,lpa19747c3f9r311,lpa19747c3f9r313],[12,9605762736,8798338884,120,5689391412,146954306160,474657325624,22272629712,136131957056,705231541904,-145942646059,11961661836,3316647660,6986132112,5342638376,375781636408,271707480392]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r278,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r296,lpa19747c3f9r297,lpa19747c3f9r94,lpa19747c3f9r308,lpa19747c3f9r313],[4,3201920912,2932779628,67464470504,68667486552,40,1896463804,48984768720,7424209904,53567904560,8074100087,3987220612,1105549220,2328710704,159999988000,101626049624,45191841112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r200,lpa19747c3f9r314,lpa19747c3f9r297,lpa19747c3f9r298,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r315,lpa19747c3f9r311],[2,1600960456,1466389814,20,15010065230,18597875479,56555493334,-8045966410,1993610306,12798966790,18597875479,1164355352,67215881258,115833887197,61402118521,1501006512,27215880618]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r246,lpa19747c3f9r167,lpa19747c3f9r200,lpa19747c3f9r317,lpa19747c3f9r295,lpa19747c3f9r297,lpa19747c3f9r298,lpa19747c3f9r150,lpa19747c3f9r94,lpa19747c3f9r308],[4,3201920912,2932779628,11349228412,15010065120,40,30020130460,38719484752,3987220612,25597933580,1501006512,2505942659,2328710704,60040260600,60040261040,159999988000,80000001160]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r200,lpa19747c3f9r318,lpa19747c3f9r314,lpa19747c3f9r317,lpa19747c3f9r297,lpa19747c3f9r310],[4,3201920912,2932779628,118894518872,40,30020130460,142515088820,47505033140,133729551032,-17494057631,3987220612,25597933580,15010068840,17484899180,1501006512,2328710704,62515098700]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r200,lpa19747c3f9r292,lpa19747c3f9r319,lpa19747c3f9r94,lpa19747c3f9r297,lpa19747c3f9r308],[8,6403841824,5865559256,142778978024,380,80,60040260920,-30020130740,17398708024,27526983153,7974441224,51195867160,120,3002013024,380040236600,4657421408,250060393660]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r295,lpa19747c3f9r167,lpa19747c3f9r200,lpa19747c3f9r320,lpa19747c3f9r321,lpa19747c3f9r297],[12,9605762736,8798338884,174248985236,221284505844,120,90060391380,701284469844,245110718360,690301958400,516319497616,-97512368253,11961661836,76793800740,90060392040,9006039072,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r246,lpa19747c3f9r265,lpa19747c3f9r296,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,27221137048,132730793760,120,5689391412,48984768720,280591251696,105418977232,289544792688,37605985896,273572130704,51997236957,3316647660,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r246,lpa19747c3f9r265,lpa19747c3f9r200,lpa19747c3f9r318,lpa19747c3f9r317,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,54168464276,111103337764,120,90060391380,90982512164,80000000720,125030197400,276158455696,52482172893,76793800740,34969805360,4503019536,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r287,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r265,lpa19747c3f9r200,lpa19747c3f9r323,lpa19747c3f9r319,lpa19747c3f9r94,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,116352988216,660,120,90060391380,125030196740,330060394200,276158455696,52482172893,76793800740,80461061772,4503019536,650521416492,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r265,lpa19747c3f9r200,lpa19747c3f9r320,lpa19747c3f9r321,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,174248985236,221284505844,120,90060391380,701284469844,245110718360,690301958400,516319497616,97512368253,76793800740,90060392040,9006039072,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r246,lpa19747c3f9r324,lpa19747c3f9r296,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,27221137048,132730793760,120,5689391412,48984768720,280591251696,105418977232,289544792688,37605985896,273572130704,51997236957,3316647660,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r246,lpa19747c3f9r324,lpa19747c3f9r200,lpa19747c3f9r318,lpa19747c3f9r317,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,54168464276,111103337764,120,90060391380,90982512164,80000000720,125030197400,276158455696,52482172893,76793800740,34969805360,4503019536,6986132112]⟩]
private theorem lpa19747c3f9k19:FQ.allOk 17 lpa19747c3f9c19=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c20:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r287,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r324,lpa19747c3f9r200,lpa19747c3f9r323,lpa19747c3f9r319,lpa19747c3f9r94,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,116352988216,660,120,90060391380,125030196740,330060394200,276158455696,52482172893,76793800740,80461061772,4503019536,650521416492,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r246,lpa19747c3f9r324,lpa19747c3f9r200,lpa19747c3f9r320,lpa19747c3f9r321,lpa19747c3f9r234],[12,9605762736,11961661836,8798338884,174248985236,221284505844,120,90060391380,701284469844,245110718360,690301958400,516319497616,97512368253,76793800740,90060392040,9006039072,6986132112]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r284,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r326],[4,3987220612,2932779628,20024171112,54431746036,39983896912,40,3002013024,4422196880,32207776,20024156232,60008037944,19991948456,-40016104688,-44514645536,-3201920912,2328710704,7511981717]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r284,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r327,lpa19747c3f9r167],[4,2932779628,20024171112,54431746036,39983896912,40,3002013024,4422196880,32207776,20024156232,60008037944,19991948456,-40016104688,-44514645536,-3201920912,2328710704,7511981717,3987220612]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r296,lpa19747c3f9r329],[28,27910544284,20529457396,115708332888,280,13275246628,114297793680,460716068072,268380653458,627105303134,136246513562,429310939316,-22413446384,16300974928,121326886233,7738844540,279915878914]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r296,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r330,lpa19747c3f9r331],[4,3987220612,2932779628,206787449640,12403578592,40,116727058580,380201306200,329011941920,-3201920912,2328710704,62524253431,6004026092,159999988000,39187814976,19593907488,3002013068]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r296,lpa19747c3f9r332,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r333],[4,3987220612,2932779628,141474424680,46692916696,40,26921649260,86292693880,100416354560,-3201920912,2328710704,13539484711,1105549220,48984768720,159999988000,48984768720,1896463804]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r296,lpa19747c3f9r332,lpa19747c3f9r220,lpa19747c3f9r334],[2,1993610306,1466389814,21659111350,20,948231902,101659105350,45330949542,139704953578,115844890908,-1600960456,1164355352,29961162113,552774610,22595920556,24492384360,85179823814]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r296,lpa19747c3f9r332,lpa19747c3f9r94,lpa19747c3f9r220,lpa19747c3f9r335],[3,2990415459,2199584721,92566333799,27278314653,30,1422347853,8074100087,29790457689,53922687910,-2401440684,1746533028,829161915,33893880834,119999991000,36738576540,51997236957]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r278,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r296,lpa19747c3f9r94,lpa19747c3f9r279,lpa19747c3f9r336,lpa19747c3f9r337],[8,7974441224,5865559256,80,60040261360,83298368965,173424874367,400161044240,177657718692,-6403841824,4657421408,65008245502,6004026048,236701607035,150133709101,240227156842,15171710432]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r278,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r332,lpa19747c3f9r94,lpa19747c3f9r279,lpa19747c3f9r338],[8,7974441224,5865559256,80,6004026048,120080521840,190620334573,51092843639,111967793936,90599340996,-6403841824,4657421408,16976037118,13442943686,129379641427,47314763029,8844393760]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r278,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r309,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r296,lpa19747c3f9r94,lpa19747c3f9r339],[20,19936103060,14663898140,703366891592,200,9482319020,244923843600,164792815360,37121049520,101626049624,658334116736,-16009604560,11643553520,86662061595,5527746100,635207124640,327585255184]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r35,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r200,lpa19747c3f9r314,lpa19747c3f9r329,lpa19747c3f9r340],[20,19936103060,14663898140,245608578244,272158806180,200,150100652300,-208984303312,245608503844,-240380787424,-16009604560,11643553520,12419962555,127989667900,63174502868,426550308736,15010065120]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r9,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r200,lpa19747c3f9r318,lpa19747c3f9r314,lpa19747c3f9r317,lpa19747c3f9r332],[4,3987220612,2932779628,118894518872,40,30020130460,142515088820,47505033140,130527630120,-3201920912,2328710704,17494057631,25597933580,15010068840,17484899180,1501006512,62515098700]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r287,lpa19747c3f9r316,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r200,lpa19747c3f9r323,lpa19747c3f9r319,lpa19747c3f9r94],[12,11961661836,8798338884,116352988216,660,120,90060391380,125030196740,330060394200,266552692960,-9605762736,6986132112,52482172893,76793800740,80461061772,4503019536,650521416492]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r35,lpa19747c3f9r166,lpa19747c3f9r172,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r325,lpa19747c3f9r236,lpa19747c3f9r286,lpa19747c3f9r328,lpa19747c3f9r200,lpa19747c3f9r320,lpa19747c3f9r321],[12,11961661836,8798338884,174248985236,221284505844,120,90060391380,701284469844,245110718360,690301958400,506713734880,-9605762736,6986132112,97512368253,76793800740,90060392040,9006039072]⟩]
private theorem lpa19747c3f9k20:FQ.allOk 17 lpa19747c3f9c20=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c21:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r284,lpa19747c3f9r277,lpa19747c3f9r237,lpa19747c3f9r238,lpa19747c3f9r286,lpa19747c3f9r341],[12,11961661836,8798338884,60072513336,163295238108,119951690736,120,9006039072,13266590640,96623328,60072468696,180024113832,59975845368,-120048314064,-130342015696,3201920912,6986132112,22535945151]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r172,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r237,lpa19747c3f9r238,lpa19747c3f9r286,lpa19747c3f9r342,lpa19747c3f9r167,lpa19747c3f9r266],[6,64462480120,81647619054,4168255095,4168255095,60,4503019536,6633295320,25597933580,25597910780,-25597933580,43032779315,3681439056,1600960456,3493066056,-1641861219,5980830918,4399169442]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r35,lpa19747c3f9r195,lpa19747c3f9r166,lpa19747c3f9r262,lpa19747c3f9r172,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r294,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r237,lpa19747c3f9r238,lpa19747c3f9r286,lpa19747c3f9r343],[12,11961661836,8798338884,76218008820,26885887372,120,9006039072,13266590640,51195867160,239268337104,50141516232,108234720608,59716970296,125657988720,3201920912,6986132112,25464055677]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r179,lpa19747c3f9r180,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r172,lpa19747c3f9r259,lpa19747c3f9r231,lpa19747c3f9r277,lpa19747c3f9r322,lpa19747c3f9r239,lpa19747c3f9r240,lpa19747c3f9r286],[6,5980830918,4399169442,60084183536,81647619054,7451977533,7451977533,60,4503019536,6567444876,65850444,29976230164,29976207364,-29976230164,37559908585,1873233200,4802881368,3493066056]⟩]
private theorem lpa19747c3f9k21:FQ.allOk 17 lpa19747c3f9c21=true:=by decide +kernel
@[reducible] private noncomputable def lpa19747c3f9c22:List FQ.C:=[⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r167,lpa19747c3f9r266,lpa19747c3f9r344,lpa19747c3f9r345,lpa19747c3f9r251],[2,1600960456,10012085556,27215873018,2483992511,2483992511,20,1501006512,2211098440,30004026572,20008052344,20656362312,20008044744,7511981717,1993610306,1466389814,5002013086,5002013086,1164355352]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r269,lpa19747c3f9r168,lpa19747c3f9r344,lpa19747c3f9r346,lpa19747c3f9r256],[2,1600960456,10012085556,27215873018,2483992511,2483992511,20,1501006512,2211098440,30004026572,20008052344,20656362312,20008044744,7511981717,1993610306,1466389814,5002013086,5002013086,1164355352]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r269,lpa19747c3f9r271,lpa19747c3f9r344,lpa19747c3f9r347,lpa19747c3f9r256],[2,1600960456,10012085556,27215873018,2483992511,2483992511,20,1501006512,2211098440,30004026572,20008052344,20656362312,20008044744,7511981717,1993610306,1466389814,5002013086,5002013086,1164355352]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r156,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r169,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r245,lpa19747c3f9r348,lpa19747c3f9r349,lpa19747c3f9r344,lpa19747c3f9r249],[2,1600960456,16180137420,27215873018,2483992511,2483992511,20,1501006512,2211098440,11499870980,13840000480,8320258584,13839992880,5455964429,10280086440,1993610306,1466389814,3460000120,1164355352]⟩,⟨[lpa19747c3f9r228,lpa19747c3f9r184,lpa19747c3f9r9,lpa19747c3f9r40,lpa19747c3f9r229,lpa19747c3f9r166,lpa19747c3f9r159,lpa19747c3f9r160,lpa19747c3f9r161,lpa19747c3f9r259,lpa19747c3f9r230,lpa19747c3f9r231,lpa19747c3f9r244,lpa19747c3f9r167,lpa19747c3f9r348,lpa19747c3f9r349,lpa19747c3f9r235,lpa19747c3f9r350,lpa19747c3f9r344],[2,10012085556,27215873018,2483992511,2483992511,20,1501006512,2211098440,30004026572,20008052344,1600960456,20008044744,7511981717,786697738,1206912568,1466389814,22257322768,1164355352,5002013086]⟩]
private theorem lpa19747c3f9k22:FQ.allOk 18 lpa19747c3f9c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x227tr4:MixRules62 .psi 256 ⟨18597875479,18597875479,-39999997000,2483992511,17516007889,-20000000000,-2505942659,0,800480228,35010065150,750503256,1105549220,-9679871188,10,996805153,733194907,0⟩ 582177676:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa19747c3f9k9 0 ζ h.q.hc h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa19747c3f9k9 1 ζ h.q.hc h.q.hi h.q.hK h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpa19747c3f9k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.modT (by decide) (130) with d3x0|d3x0
      ·rcases step53 k (63) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ezr erz az hz.hw z0x0 d1x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.pay.floor un av ue ezr erz z0x0 d1x1 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.pay.floor ezr erz z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 av ezr erz az z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.pay.pole.1 ezr z0x0 d0x0 d1x1 d2x0 d2x1 ve vr d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.pay.pole.1 ezr z0x0 d0x0 d1x1 d2x0 d2x1 ve vr d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut ez erz hz.hw z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit h.pay.pole.1 un ez ezr erz hz.hw z0x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.limit ut ez ezr erz hz.hw z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit re ut ez hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 7 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz ut erz hz.hw z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 d1x0 d2x0 d3x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 11 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez hz.hw z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz re ut hz.hw z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz re ut hz.hw z0x0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit re ut hz.hw z0x0 d1x0 d2x0 d3x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz re ut hz.hw z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit re ut hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 3 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k12 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz ut ez hz.hw z0x0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 0 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k13 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpa19747c3f9k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.cz h.pay.floor ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.cz av ezr erz az z0x0 d0x0 d2x1 d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.pay.pole.1 ezr z0x0 d0x0 d1x1 d2x0 d2x1 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 13 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 14 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k14 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpa19747c3f9k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.pay.floor av ez ezr erz hz.hw z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ezr erz az z0x0 d0x0 d2x1 d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.cz h.limit ut ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.pay.pole.1 un ezr z0x0 d0x0 d1x1 d2x1 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.cz h.limit ut ez ezr erz hz.hw z0x0 d1x0 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.cz ut ez erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 14 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.cz h.limit re ut ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k15 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa19747c3f9k9 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa19747c3f9k9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpa19747c3f9k9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 0 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 1 ζ h.q.hL h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 3 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 4 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 1 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpa19747c3f9k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 5 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her d0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpa19747c3f9k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpa19747c3f9k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm ie gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 6 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpa19747c3f9k22 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs hL hX d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 8 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie hs hL hX d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpa19747c3f9k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpa19747c3f9k22 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 9 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hg ie hs wax1 wax2 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpa19747c3f9k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpa19747c3f9k22 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax1 wax2 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 10 ζ h.q.hc h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv ie hs g0x0 wax1 wax2 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpa19747c3f9k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lpa19747c3f9k22 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs rv lmu xmu d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut ur ie hs rv g0x0 wax0 wax1 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lpa19747c3f9k22 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs hL lmu2 xmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 11 ζ h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ur cm ie hs rv lmu2 xmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpa19747c3f9k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpa19747c3f9k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 12 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpa19747c3f9k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpa19747c3f9k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d2x0 d3x0 d4x0
       ·rcases step53 k (141) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpa19747c3f9k7 2 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d3x2 d4x0 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 13 ζ h.q.hc h.q.hL h.q.hX h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 d0x1 d2x0 d3x1 d3x2 d4x0 d5x0
        ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
         ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d3x1 d5x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.pos um hg high.eq wax0 d0x1 d2x0 d3x2 d4x0 d5x2
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpa19747c3f9k4 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k17 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpa19747c3f9k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 1 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 d0x2 d1x0 d2x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpa19747c3f9k16 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 d0x2 d2x0 d3x0 d4x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 d0x2 d2x0 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 5 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x2 d1x0 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv hg high.eq wax0 wax1 d0x2 d2x0 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpa19747c3f9k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 7 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0
           ·exact False.elim (FQ.f6 lpa19747c3f9k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d6x4)
        ·rcases step53 p (283) with d5x0|d5x0
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpa19747c3f9k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (355) with d9x0|d9x0
             ·rcases splitGap53 h.modT (by decide) (88) with d10x0|d10x0
              ·exact False.elim (FQ.f11 lpa19747c3f9k8 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d6x0 d10x0)
              ·exact False.elim (FQ.f2 lpa19747c3f9k1 3 un d9x0 d10x0)
             ·rcases step53 k (212) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lpa19747c3f9k6 6 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d10x0)
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpa19747c3f9k6 7 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 8 ζ h.q.hc h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d6x0 d7x0 d8x0 d10x0 d11x0
            ·exact False.elim (FQ.f6 lpa19747c3f9k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
           ·exact False.elim (FQ.f2 lpa19747c3f9k1 4 un d4x0 d7x4)
         ·rcases step53 r (170) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lpa19747c3f9k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d6x0)
          ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
           ·rcases h.uCases with d8x0|⟨d8x0,d8x1,d8x2,d8x3,d8x4⟩
            ·rcases step53 T (352) with d9x0|d9x0
             ·rcases step53 p (286) with d10x0|d10x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpa19747c3f9k6 8 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d6x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 9 ζ h.q.hc h.q.hX h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d11x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 10 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d6x0 d7x0 d8x0 d11x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 11 ζ h.q.hc h.q.hX h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d6x0 d7x0 d8x0 d10x0 d11x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 12 ζ h.q.hc h.q.hX h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d6x0 d7x0 d8x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 13 ζ h.q.hc h.q.hX h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d5x0 d6x0 d7x0 d8x0 d9x0 d10x0
            ·exact False.elim (FQ.f6 lpa19747c3f9k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d8x2)
           ·exact False.elim (FQ.f2 lpa19747c3f9k1 4 un d4x0 d7x4)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (304) with d6x0|d6x0
          ·rcases step53 T (340) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f11 lpa19747c3f9k8 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 14 ζ h.q.hc h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k18 15 ζ h.q.hc h.q.hX h.q.hv.1 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 0 ζ h.q.hc h.q.hX h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 1 ζ h.q.hc h.q.hX h.q.hv.1 h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lpa19747c3f9k7 3 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d6x0 d7x0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lpa19747c3f9k5 0 h.q.hv.1 ya hg ie lm d3x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 3 ζ h.q.hc h.q.hX h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d8x0
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lpa19747c3f9k3 0 hg high.eq wax0 d5x2 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor um high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d7x0
        ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lpa19747c3f9k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (798) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpa19747c3f9k7 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d5x0)
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 5 ζ h.q.hc h.q.hX h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 6 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.cz ut g0x0 wax1 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f7 lpa19747c3f9k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 7 ζ h.q.hc h.q.hX h.q.hi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (213) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lpa19747c3f9k6 9 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 8 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d0x3 d1x0 d2x2 d4x0
       ·exact False.elim (FQ.f3 lpa19747c3f9k2 4 h.q.he.2 d0x1 d1x0 d3x0)
     ·exact False.elim (FQ.f6 lpa19747c3f9k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lpa19747c3f9k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k19 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lpa19747c3f9k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 3 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d1x0 d2x0)
     ·rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 4 ζ h.q.hL h.q.hX h.q.ha h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases splitGap53 h.modT (by decide) (42) with d6x0|d6x0
         ·rcases step53 p (146) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (362) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 7 ζ h.q.hL h.q.hX h.q.hv.1 h.cz h.pay.floor ie lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d3x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.cz h.pay.floor lm high.eq g0x0 g0x1 y2 d2x1 d3x0 d4x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (171) with d6x0|d6x0
         ·rcases step53 T (180) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 9 ζ h.q.hL h.q.hX h.cz um ie lm high.eq g0x0 g0x1 y2 d0x0 d2x1 d4x0 d5x2 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 10 ζ h.q.hL h.q.hX h.cz h.pay.floor um ie lm high.eq g0x0 g0x1 y2 d0x0 d3x0 d4x0 d5x2 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 11 ζ h.q.hL h.q.hX h.q.he.1 h.cz h.pay.floor um ie high.eq high.w5 g0x0 g0x1 y2 d0x0 d2x1 d4x0 d6x0
       ·exact False.elim (FQ.f1 lpa19747c3f9k0 0 d1x0 d4x4)
    ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·rcases step53 p (373) with d3x0|d3x0
      ·exact False.elim (FQ.f9 lpa19747c3f9k7 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 d0x0 d1x1 d1x3 d2x0 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 12 ζ h.q.hL h.q.hX h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 13 ζ h.q.hL h.q.hX h.q.hi h.cz ut ie high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x2 d1x3 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3 d2x0
     ·exact False.elim (FQ.f6 lpa19747c3f9k4 3 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k20 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k21 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av ie la high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k21 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq high.w2 g0x0 g0x1 y2 d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k21 2 ζ h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lpa19747c3f9k21 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av ie high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x227tr4

section ProofsLocalPay72PriceProofG25663x217tr1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpcde5efc658r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpcde5efc658r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpcde5efc658r2:FQ.R:=.le (.mul (2) (.k 256)) (.v 0)
private noncomputable def lpcde5efc658r3:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def lpcde5efc658r4:FQ.R:=.le (.k 256) (.v 0)
private noncomputable def lpcde5efc658r5:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lpcde5efc658r6:FQ.R:=.le (.v 1) (.k 256)
private noncomputable def lpcde5efc658r7:FQ.R:=.le (.v 1) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r8:FQ.R:=.le (.v 1) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r9:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def lpcde5efc658r10:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 0))
private noncomputable def lpcde5efc658r11:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpcde5efc658r12:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lpcde5efc658r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpcde5efc658r14:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpcde5efc658r15:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpcde5efc658r16:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lpcde5efc658r17:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lpcde5efc658r18:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpcde5efc658r19:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 256)
private noncomputable def lpcde5efc658r20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r21:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lpcde5efc658r22:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lpcde5efc658r23:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r24:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lpcde5efc658r25:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 4)
private noncomputable def lpcde5efc658r26:FQ.R:=.le (.v 3) (.k 172)
private noncomputable def lpcde5efc658r27:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpcde5efc658r28:FQ.R:=.le (.k 256) (.v 1)
private noncomputable def lpcde5efc658r29:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lpcde5efc658r30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r31:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lpcde5efc658r32:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lpcde5efc658r33:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 115))
private noncomputable def lpcde5efc658r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpcde5efc658r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpcde5efc658r36:FQ.R:=.le (.k 256) (.v 3)
private noncomputable def lpcde5efc658r37:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lpcde5efc658r38:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lpcde5efc658r39:FQ.R:=.le (.v 5) (.k 170)
private noncomputable def lpcde5efc658r40:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpcde5efc658r41:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpcde5efc658r42:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lpcde5efc658r43:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcde5efc658r44:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lpcde5efc658r45:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lpcde5efc658r46:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lpcde5efc658r47:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lpcde5efc658r48:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lpcde5efc658r49:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpcde5efc658r50:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpcde5efc658r51:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lpcde5efc658r52:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpcde5efc658r53:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpcde5efc658r54:FQ.R:=.le (.v 6) (.k 172)
private noncomputable def lpcde5efc658r55:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lpcde5efc658r56:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lpcde5efc658r57:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lpcde5efc658r58:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def lpcde5efc658r59:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lpcde5efc658r60:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lpcde5efc658r61:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lpcde5efc658r62:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcde5efc658r63:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpcde5efc658r64:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpcde5efc658r65:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcde5efc658r66:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lpcde5efc658r67:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lpcde5efc658r68:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 256)
private noncomputable def lpcde5efc658r69:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lpcde5efc658r70:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r71:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lpcde5efc658r72:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcde5efc658r73:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def lpcde5efc658r74:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lpcde5efc658r75:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lpcde5efc658r76:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 256))
private noncomputable def lpcde5efc658r77:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 256))
private noncomputable def lpcde5efc658r78:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 256))
private noncomputable def lpcde5efc658r79:FQ.R:=.le (.v 4) (.k 165)
private noncomputable def lpcde5efc658r80:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lpcde5efc658r81:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lpcde5efc658r82:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpcde5efc658r83:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def lpcde5efc658r84:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r85:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 85))
private noncomputable def lpcde5efc658r86:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def lpcde5efc658r87:FQ.R:=.le (.v 5) (.k 286)
private noncomputable def lpcde5efc658r88:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpcde5efc658r89:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpcde5efc658r90:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lpcde5efc658r91:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lpcde5efc658r92:FQ.R:=.eq (.v 4) (.k 256)
private noncomputable def lpcde5efc658r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r94:FQ.R:=.le (.v 7) (.k 212)
private noncomputable def lpcde5efc658r95:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lpcde5efc658r96:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lpcde5efc658r97:FQ.R:=.eq (.v 2) (.k 256)
private noncomputable def lpcde5efc658r98:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r99:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lpcde5efc658r100:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpcde5efc658r101:FQ.R:=.le (.v 6) (.k 213)
private noncomputable def lpcde5efc658r102:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpcde5efc658r103:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpcde5efc658r104:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def lpcde5efc658r105:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpcde5efc658r106:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r107:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 114))
private noncomputable def lpcde5efc658r108:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpcde5efc658r109:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lpcde5efc658r110:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lpcde5efc658r111:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r112:FQ.R:=.le (.v 8) (.k 230)
private noncomputable def lpcde5efc658r113:FQ.R:=.le (.mul (2) (.add (.k 114) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lpcde5efc658r114:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpcde5efc658r115:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpcde5efc658r116:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lpcde5efc658r117:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lpcde5efc658r118:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r119:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lpcde5efc658r120:FQ.R:=.le (.v 8) (.k 213)
private noncomputable def lpcde5efc658r121:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpcde5efc658r122:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpcde5efc658r123:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r124:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lpcde5efc658r125:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lpcde5efc658r126:FQ.R:=.le (.v 8) (.k 798)
private noncomputable def lpcde5efc658r127:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lpcde5efc658r128:FQ.R:=.eq (.v 3) (.k 256)
private noncomputable def lpcde5efc658r129:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r130:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lpcde5efc658r131:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 85))
private noncomputable def lpcde5efc658r132:FQ.R:=.le (.v 9) (.k 286)
private noncomputable def lpcde5efc658r133:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lpcde5efc658r134:FQ.R:=.le (.v 7) (.k 355)
private noncomputable def lpcde5efc658r135:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 6)
private noncomputable def lpcde5efc658r136:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lpcde5efc658r137:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lpcde5efc658r138:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lpcde5efc658r139:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def lpcde5efc658r140:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r141:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lpcde5efc658r142:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 85))
private noncomputable def lpcde5efc658r143:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def lpcde5efc658r144:FQ.R:=.le (.v 9) (.k 355)
private noncomputable def lpcde5efc658r145:FQ.R:=.le (.v 10) (.k 271)
private noncomputable def lpcde5efc658r146:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lpcde5efc658r147:FQ.R:=.le (.v 10) (.k 304)
private noncomputable def lpcde5efc658r148:FQ.R:=.le (.v 9) (.k 340)
private noncomputable def lpcde5efc658r149:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28035890869) (.sub (.v 0) (.v 1))) (.mul (28035890869) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (5226569087) (.v 3))) (.mul (19443186744) (.sub (.v 4) (.v 5)))) (.mul (-24669755431) (.v 6))) (.mul (-4263350467) (.sub (.v 7) (.v 5)))) (.mul (675026912) (.v 8))) (.mul (603108941) (.v 9))) (.mul (897731317) (.v 10))) (.mul (1695472548) (.v 11))) (.mul (1031410637) (.v 12))) (.mul (1062961759) (.v 13))) (.k 0)
private noncomputable def lpcde5efc658r150:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpcde5efc658r151:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpcde5efc658r152:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lpcde5efc658r153:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpcde5efc658r154:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpcde5efc658r155:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcde5efc658r156:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpcde5efc658r157:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpcde5efc658r158:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpcde5efc658r159:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpcde5efc658r160:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpcde5efc658r161:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lpcde5efc658r162:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def lpcde5efc658r163:FQ.R:=.le (.mul (0) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r164:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def lpcde5efc658r165:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpcde5efc658r166:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpcde5efc658r167:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lpcde5efc658r168:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpcde5efc658r169:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpcde5efc658r170:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def lpcde5efc658r171:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r172:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def lpcde5efc658r173:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lpcde5efc658r174:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpcde5efc658r175:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpcde5efc658r176:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lpcde5efc658r177:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lpcde5efc658r178:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def lpcde5efc658r179:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcde5efc658r180:FQ.R:=.le (.mul (-3) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r181:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lpcde5efc658r182:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lpcde5efc658r183:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lpcde5efc658r184:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lpcde5efc658r185:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lpcde5efc658r186:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def lpcde5efc658r187:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpcde5efc658r188:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lpcde5efc658r189:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lpcde5efc658r190:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lpcde5efc658r191:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r192:FQ.R:=.le (.v 14) (.k 1)
private noncomputable def lpcde5efc658r193:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcde5efc658r194:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcde5efc658r195:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcde5efc658r196:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcde5efc658r197:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcde5efc658r198:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcde5efc658r199:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r200:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lpcde5efc658r201:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpcde5efc658r202:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lpcde5efc658r203:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lpcde5efc658r204:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lpcde5efc658r205:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lpcde5efc658r206:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpcde5efc658r207:FQ.R:=.le (.v 14) (.mul (2) (.v 4))
private noncomputable def lpcde5efc658r208:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpcde5efc658r209:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r210:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r211:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.v 14) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lpcde5efc658r212:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r213:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lpcde5efc658r214:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r215:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r216:FQ.R:=.le (.mul (3) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r217:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (28035890869) (.sub (.v 0) (.v 1))) (.mul (28035890869) (.v 1))) (.mul (-39999997000) (.v 2))) (.mul (5226569087) (.v 3))) (.mul (19443186744) (.sub (.v 4) (.v 5)))) (.mul (-24669755431) (.v 6))) (.mul (-4263350467) (.sub (.v 7) (.v 5)))) (.mul (675026912) (.v 8))) (.mul (40000000120) (.v 6))) (.mul (603108941) (.v 9))) (.mul (897731317) (.v 10))) (.mul (-10503412900) (.v 11))) (.mul (1695472548) (.v 12))) (.mul (1031410637) (.v 13))) (.mul (1062961759) (.v 14))) (.k 0)
private noncomputable def lpcde5efc658r218:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r219:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lpcde5efc658r220:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpcde5efc658r221:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def lpcde5efc658r222:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpcde5efc658r223:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lpcde5efc658r224:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lpcde5efc658r225:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpcde5efc658r226:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def lpcde5efc658r227:FQ.R:=.le (.mul (2) (.k 256)) (.v 11)
private noncomputable def lpcde5efc658r228:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lpcde5efc658r229:FQ.R:=.eq (.v 11) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r230:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lpcde5efc658r231:FQ.R:=.le (.mul (4) (.k 256)) (.v 11)
private noncomputable def lpcde5efc658r232:FQ.R:=.le (.mul (4) (.k 256)) (.v 8)
private noncomputable def lpcde5efc658r233:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lpcde5efc658r234:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lpcde5efc658r235:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def lpcde5efc658r236:FQ.R:=.le (.mul (2) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r237:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lpcde5efc658r238:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lpcde5efc658r239:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lpcde5efc658r240:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def lpcde5efc658r241:FQ.R:=.le (.mul (4) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r242:FQ.R:=.le (.mul (6) (.k 256)) (.v 14)
private noncomputable def lpcde5efc658r243:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r244:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def lpcde5efc658r245:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def lpcde5efc658r246:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 115))
private noncomputable def lpcde5efc658r247:FQ.R:=.le (.mul (2) (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcde5efc658r248:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 256))
private noncomputable def lpcde5efc658r249:FQ.R:=.le (.mul (0) (.k 256)) (.v 14)
private noncomputable def lpcde5efc658r250:FQ.R:=.le (.mul (2) (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcde5efc658r251:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcde5efc658r252:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lpcde5efc658r253:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lpcde5efc658r254:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lpcde5efc658r255:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lpcde5efc658r256:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lpcde5efc658r257:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lpcde5efc658r258:FQ.R:=.le (.mul (5) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r259:FQ.R:=.le (.mul (7) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r260:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lpcde5efc658r261:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def lpcde5efc658r262:FQ.R:=.le (.mul (2) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r263:FQ.R:=.le (.v 15) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r264:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 256))
private noncomputable def lpcde5efc658r265:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lpcde5efc658r266:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r267:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lpcde5efc658r268:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpcde5efc658r269:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lpcde5efc658r270:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpcde5efc658r271:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lpcde5efc658r272:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def lpcde5efc658r273:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def lpcde5efc658r274:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lpcde5efc658r275:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 256))
private noncomputable def lpcde5efc658r276:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def lpcde5efc658r277:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lpcde5efc658r278:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 89))
private noncomputable def lpcde5efc658r279:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def lpcde5efc658r280:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lpcde5efc658r281:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lpcde5efc658r282:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcde5efc658r283:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lpcde5efc658r284:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 256))
private noncomputable def lpcde5efc658r285:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lpcde5efc658r286:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def lpcde5efc658r287:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 85))
private noncomputable def lpcde5efc658r288:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 86))
private noncomputable def lpcde5efc658r289:FQ.R:=.le (.v 9) (.k 322)
private noncomputable def lpcde5efc658r290:FQ.R:=.le (.add (.k 322) (.k 1)) (.v 9)
private noncomputable def lpcde5efc658r291:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def lpcde5efc658r292:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def lpcde5efc658r293:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 87))
private noncomputable def lpcde5efc658r294:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def lpcde5efc658r295:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def lpcde5efc658r296:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lpcde5efc658r297:FQ.R:=.le (.add (.k 212) (.k 1)) (.v 3)
private noncomputable def lpcde5efc658r298:FQ.R:=.le (.mul (4) (.add (.k 87) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcde5efc658r299:FQ.R:=.le (.add (.k 286) (.k 1)) (.v 9)
private noncomputable def lpcde5efc658r300:FQ.R:=.le (.v 9) (.k 304)
private noncomputable def lpcde5efc658r301:FQ.R:=.le (.v 10) (.k 340)
private noncomputable def lpcde5efc658r302:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpcde5efc658r303:FQ.R:=.le (.mul (2) (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcde5efc658r304:FQ.R:=.le (.add (.k 304) (.k 1)) (.v 9)
private noncomputable def lpcde5efc658r305:FQ.R:=.le (.v 10) (.k 347)
private noncomputable def lpcde5efc658r306:FQ.R:=.le (.add (.k 347) (.k 1)) (.v 10)
private noncomputable def lpcde5efc658r307:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def lpcde5efc658r308:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 86))
private noncomputable def lpcde5efc658r309:FQ.R:=.le (.mul (2) (.add (.k 86) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpcde5efc658r310:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lpcde5efc658r311:FQ.R:=.le (.add (.k 798) (.k 1)) (.v 9)
private noncomputable def lpcde5efc658r312:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lpcde5efc658r314:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r315:FQ.R:=.le (.v 9) (.k 829)
private noncomputable def lpcde5efc658r316:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 9)
private noncomputable def lpcde5efc658r317:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r318:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lpcde5efc658r319:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lpcde5efc658r320:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lpcde5efc658r321:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpcde5efc658r322:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 215))
private noncomputable def lpcde5efc658r323:FQ.R:=.le (.mul (4) (.add (.k 215) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpcde5efc658r324:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def lpcde5efc658r325:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 256))
private noncomputable def lpcde5efc658r326:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def lpcde5efc658r327:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpcde5efc658r328:FQ.R:=.le (.mul (8) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r329:FQ.R:=.eq (.v 11) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r330:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 256))
private noncomputable def lpcde5efc658r331:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 256))
private noncomputable def lpcde5efc658r332:FQ.R:=.le (.mul (11) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r333:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 256))
private noncomputable def lpcde5efc658r334:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 256))
private noncomputable def lpcde5efc658r335:FQ.R:=.le (.mul (17) (.k 256)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpcde5efc658r336:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lpcde5efc658r337:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def lpcde5efc658r338:FQ.R:=.le (.v 16) (.mul (2) (.k 256))
private noncomputable def lpcde5efc658r339:FQ.R:=.le (.v 16) (.mul (3) (.k 256))
private noncomputable def lpcde5efc658r340:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def lpcde5efc658r341:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lpcde5efc658r342:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lpcde5efc658r343:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
@[reducible] private noncomputable def lpcde5efc658c0:List FQ.C:=[⟨[lpcde5efc658r0,lpcde5efc658r1],[1,1]⟩,⟨[lpcde5efc658r1,lpcde5efc658r0],[1,1]⟩,⟨[lpcde5efc658r2,lpcde5efc658r3],[1,1]⟩]
private theorem lpcde5efc658k0:FQ.allOk 1 lpcde5efc658c0=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c1:List FQ.C:=[⟨[lpcde5efc658r4,lpcde5efc658r5,lpcde5efc658r6],[4,1,1]⟩,⟨[lpcde5efc658r4,lpcde5efc658r5,lpcde5efc658r7],[4,1,1]⟩,⟨[lpcde5efc658r4,lpcde5efc658r5,lpcde5efc658r8],[4,1,1]⟩,⟨[lpcde5efc658r1,lpcde5efc658r9,lpcde5efc658r10],[2,1,1]⟩,⟨[lpcde5efc658r11,lpcde5efc658r12,lpcde5efc658r13],[2,1,1]⟩,⟨[lpcde5efc658r14,lpcde5efc658r0,lpcde5efc658r15],[1,1,1]⟩]
private theorem lpcde5efc658k1:FQ.allOk 2 lpcde5efc658c1=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c2:List FQ.C:=[⟨[lpcde5efc658r16,lpcde5efc658r17],[1,1]⟩,⟨[lpcde5efc658r18,lpcde5efc658r19],[1,1]⟩,⟨[lpcde5efc658r20,lpcde5efc658r21],[1,1]⟩,⟨[lpcde5efc658r21,lpcde5efc658r20],[1,1]⟩]
private theorem lpcde5efc658k2:FQ.allOk 3 lpcde5efc658c2=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c3:List FQ.C:=[⟨[lpcde5efc658r4,lpcde5efc658r22,lpcde5efc658r23,lpcde5efc658r24,lpcde5efc658r25,lpcde5efc658r26],[8,-4,1,4,4,8]⟩]
private theorem lpcde5efc658k3:FQ.allOk 5 lpcde5efc658c3=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c4:List FQ.C:=[⟨[lpcde5efc658r27,lpcde5efc658r28,lpcde5efc658r29,lpcde5efc658r30,lpcde5efc658r31,lpcde5efc658r32,lpcde5efc658r33],[10,12,-6,1,-6,2,10]⟩,⟨[lpcde5efc658r11,lpcde5efc658r34,lpcde5efc658r35,lpcde5efc658r36,lpcde5efc658r37,lpcde5efc658r38,lpcde5efc658r39],[3,2,3,4,1,1,6]⟩,⟨[lpcde5efc658r27,lpcde5efc658r40,lpcde5efc658r41,lpcde5efc658r36,lpcde5efc658r42,lpcde5efc658r43,lpcde5efc658r44],[5,3,3,4,1,6,3]⟩,⟨[lpcde5efc658r27,lpcde5efc658r40,lpcde5efc658r45,lpcde5efc658r46,lpcde5efc658r47,lpcde5efc658r48],[2,1,1,1,-3,1]⟩]
private theorem lpcde5efc658k4:FQ.allOk 6 lpcde5efc658c4=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c5:List FQ.C:=[⟨[lpcde5efc658r11,lpcde5efc658r49,lpcde5efc658r36,lpcde5efc658r50,lpcde5efc658r51,lpcde5efc658r52,lpcde5efc658r53,lpcde5efc658r54],[3,3,4,3,1,2,3,8]⟩,⟨[lpcde5efc658r11,lpcde5efc658r34,lpcde5efc658r35,lpcde5efc658r36,lpcde5efc658r55,lpcde5efc658r56,lpcde5efc658r57,lpcde5efc658r58],[3,3,5,6,1,-1,1,9]⟩,⟨[lpcde5efc658r27,lpcde5efc658r59,lpcde5efc658r36,lpcde5efc658r60,lpcde5efc658r61,lpcde5efc658r62,lpcde5efc658r63,lpcde5efc658r48],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lpcde5efc658k5:FQ.allOk 7 lpcde5efc658c5=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c6:List FQ.C:=[⟨[lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r41,lpcde5efc658r64,lpcde5efc658r65,lpcde5efc658r66,lpcde5efc658r67,lpcde5efc658r68,lpcde5efc658r69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r41,lpcde5efc658r64,lpcde5efc658r65,lpcde5efc658r66,lpcde5efc658r67,lpcde5efc658r70,lpcde5efc658r69],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r41,lpcde5efc658r64,lpcde5efc658r65,lpcde5efc658r66,lpcde5efc658r67,lpcde5efc658r71,lpcde5efc658r69],[1,51,43,2,2,1,4,1,1]⟩,⟨[lpcde5efc658r11,lpcde5efc658r34,lpcde5efc658r35,lpcde5efc658r64,lpcde5efc658r72,lpcde5efc658r73,lpcde5efc658r74,lpcde5efc658r75,lpcde5efc658r76],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcde5efc658r11,lpcde5efc658r34,lpcde5efc658r35,lpcde5efc658r64,lpcde5efc658r72,lpcde5efc658r73,lpcde5efc658r74,lpcde5efc658r75,lpcde5efc658r77],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lpcde5efc658r11,lpcde5efc658r34,lpcde5efc658r35,lpcde5efc658r64,lpcde5efc658r72,lpcde5efc658r73,lpcde5efc658r75,lpcde5efc658r78,lpcde5efc658r79],[56,24,4,8,8,8,-4,-1,20]⟩,⟨[lpcde5efc658r80,lpcde5efc658r81,lpcde5efc658r82,lpcde5efc658r83,lpcde5efc658r84,lpcde5efc658r85,lpcde5efc658r86,lpcde5efc658r87,lpcde5efc658r88],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lpcde5efc658r11,lpcde5efc658r34,lpcde5efc658r89,lpcde5efc658r90,lpcde5efc658r91,lpcde5efc658r92,lpcde5efc658r93,lpcde5efc658r94],[12,8,4,4,12,8,-3,12]⟩,⟨[lpcde5efc658r27,lpcde5efc658r95,lpcde5efc658r96,lpcde5efc658r97,lpcde5efc658r98,lpcde5efc658r99,lpcde5efc658r100,lpcde5efc658r101],[14,4,12,8,-3,6,6,12]⟩]
private theorem lpcde5efc658k6:FQ.allOk 8 lpcde5efc658c6=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c7:List FQ.C:=[⟨[lpcde5efc658r27,lpcde5efc658r40,lpcde5efc658r41,lpcde5efc658r64,lpcde5efc658r102,lpcde5efc658r103,lpcde5efc658r104,lpcde5efc658r105,lpcde5efc658r106,lpcde5efc658r107],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r35,lpcde5efc658r108,lpcde5efc658r73,lpcde5efc658r109,lpcde5efc658r110,lpcde5efc658r111,lpcde5efc658r112,lpcde5efc658r113],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lpcde5efc658r11,lpcde5efc658r114,lpcde5efc658r115,lpcde5efc658r116,lpcde5efc658r117,lpcde5efc658r83,lpcde5efc658r118,lpcde5efc658r119,lpcde5efc658r120,lpcde5efc658r121],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lpcde5efc658r27,lpcde5efc658r40,lpcde5efc658r41,lpcde5efc658r122,lpcde5efc658r92,lpcde5efc658r123,lpcde5efc658r124,lpcde5efc658r125,lpcde5efc658r62,lpcde5efc658r126],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lpcde5efc658k7:FQ.allOk 9 lpcde5efc658c7=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c8:List FQ.C:=[⟨[lpcde5efc658r27,lpcde5efc658r40,lpcde5efc658r127,lpcde5efc658r128,lpcde5efc658r129,lpcde5efc658r130,lpcde5efc658r131,lpcde5efc658r132,lpcde5efc658r133,lpcde5efc658r134,lpcde5efc658r135],[20,40,20,40,15,4,40,4,192,16,220]⟩]
private theorem lpcde5efc658k8:FQ.allOk 10 lpcde5efc658c8=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c9:List FQ.C:=[⟨[lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r136,lpcde5efc658r137,lpcde5efc658r138,lpcde5efc658r139,lpcde5efc658r140,lpcde5efc658r141,lpcde5efc658r142,lpcde5efc658r143,lpcde5efc658r144,lpcde5efc658r145],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r136,lpcde5efc658r137,lpcde5efc658r138,lpcde5efc658r146,lpcde5efc658r139,lpcde5efc658r140,lpcde5efc658r141,lpcde5efc658r147,lpcde5efc658r148,lpcde5efc658r120],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lpcde5efc658k9:FQ.allOk 11 lpcde5efc658c9=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c10:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r155,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r158,lpcde5efc658r159,lpcde5efc658r160,lpcde5efc658r161],[1,675026912,13876213984,1695472548,603108941,897731317,10510078546,4669756931,10510078946,9489919554,400,-5226568687,1031410637,1062961759]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r155,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r158,lpcde5efc658r159,lpcde5efc658r160,lpcde5efc658r162,lpcde5efc658r163],[1,675026912,13876213984,603108941,897731317,10510078546,4669756931,10510078946,9489919554,400,-5226568687,1031410637,1695472548,1062961759]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r167,lpcde5efc658r168,lpcde5efc658r169,lpcde5efc658r158,lpcde5efc658r170,lpcde5efc658r171],[1,675026912,1031410637,28035890469,1695472548,603108941,897731317,7706383249,5677990394,24669755431,3811929160,15179836277,4860796686,1062961759]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r167,lpcde5efc658r168,lpcde5efc658r169,lpcde5efc658r158,lpcde5efc658r170,lpcde5efc658r162,lpcde5efc658r163],[1,675026912,1031410637,28035890469,603108941,897731317,7706383249,5677990394,24669755431,3811929160,15179836277,4860796686,1695472548,1062961759]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r167,lpcde5efc658r168,lpcde5efc658r169,lpcde5efc658r158,lpcde5efc658r172,lpcde5efc658r173],[1,675026912,1031410637,28035890469,1695472548,603108941,897731317,7706383249,5677990394,24669755431,3811929160,15179836277,3797834927,1062961759]⟩]
private theorem lpcde5efc658k10:FQ.allOk 14 lpcde5efc658c10=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c11:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r176,lpcde5efc658r177,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r179,lpcde5efc658r180],[4,2700107648,4125642548,34190324329,101456524839,1721181765,19839926559,6781890192,1514704447,6003361032,16865974421,110000010600,-17233291151,897731317,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r176,lpcde5efc658r177,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r179,lpcde5efc658r162,lpcde5efc658r163],[4,2700107648,4125642548,34190324329,101456524839,1721181765,19839926559,1514704447,6003361032,16865974421,110000010600,-17233291151,897731317,6781890192,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r177,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r179,lpcde5efc658r180],[12,8100322944,12376927644,114688608563,377075387973,41516452023,14078646267,20345670576,36186536460,23333243217,366352938528,-57758691241,1514704447,2693193951,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r177,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r179,lpcde5efc658r162,lpcde5efc658r163],[12,8100322944,12376927644,114688608563,377075387973,41516452023,14078646267,36186536460,23333243217,366352938528,-57758691241,1514704447,2693193951,20345670576,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r185,lpcde5efc658r88,lpcde5efc658r180],[12,8100322944,12376927644,20345670576,222438644028,45959518108,59166295514,63825444296,174189923948,-104460360023,2412435764,48393519710,258625180488,305810040052,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r182,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r185,lpcde5efc658r88,lpcde5efc658r162,lpcde5efc658r163],[12,8100322944,12376927644,222438644028,45959518108,59166295514,63825444296,174189923948,-104460360023,2412435764,48393519710,258625180488,305810040052,20345670576,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r185,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180],[12,8100322944,12376927644,112074164376,20345670576,10772775804,-104460360023,2412435764,258625180488,479999964000,222438644028,182158035324,283974886352,554662250460,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r185,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r162,lpcde5efc658r163],[12,8100322944,12376927644,112074164376,10772775804,-104460360023,2412435764,258625180488,479999964000,222438644028,182158035324,283974886352,554662250460,20345670576,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r191,lpcde5efc658r180,lpcde5efc658r192],[4,2700107648,4125642548,17083195398,35337909784,37497422604,6781890192,30359672554,109731127712,-17288747907,26768747286,300811712,1206217882,4251847036,12663802244]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r193],[4,2700107648,4125642548,84628425756,49204958876,12470629828,6781890192,12062178820,30359672554,12663802244,110332751136,-17288747907,26768747286,4251847036,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r180,lpcde5efc658r194,lpcde5efc658r195],[20,13500538240,20628212740,117613679080,60152270800,33909450960,123629905320,17954626340,188991171580,246293948560,183782156840,-86443739535,21259235180,3165950561,2865138849]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r180,lpcde5efc658r196],[4,2700107648,4125642548,35778087052,956243596,12663802244,18501719238,6781890192,30359672554,74146214676,-17288747907,26768747286,18093268230,4251847036,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r197],[12,8100322944,12376927644,45589001662,37991406732,75032791338,20345670576,24124357640,56326846596,34752171066,186252107568,-51866243721,45554070792,12755541108,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r198],[24,16200645888,24753855288,91178003324,75982813464,198314297956,40691341152,24124357640,160902408472,21255626852,420752930416,-103732487442,139356856864,25511082216,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r191,lpcde5efc658r162,lpcde5efc658r163],[4,2700107648,4125642548,17684818822,49204958876,12663802244,12470629828,12062178820,30359672554,110332751136,-17288747907,26768747286,1206217882,6781890192,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r200,lpcde5efc658r192],[20,13500538240,20628212740,350422751560,172177373240,188991171580,33909450960,151798362770,545647521440,-86443739535,133843736430,75202928,21259235180,5955886482,61814952660]⟩]
private theorem lpcde5efc658k11:FQ.allOk 15 lpcde5efc658c11=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c12:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r88,lpcde5efc658r195],[4,2700107648,4125642548,12255352836,36594987468,6781890192,12062178820,30359672554,12663802244,62084035856,-17288747907,26768747286,4251847036,23168114044,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r88,lpcde5efc658r196],[4,2700107648,4125642548,48657166288,6781890192,30359672554,601623424,62084035856,-17288747907,26768747286,603108941,4251847036,2822370689,35230292864,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r88,lpcde5efc658r197],[12,8100322944,12376927644,48828237328,109784962404,20345670576,24124357640,91079017662,37991406732,186252107568,-51866243721,80306241858,12755541108,69504342132,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r88,lpcde5efc658r198],[24,16200645888,24753855288,145905189936,219569924808,40691341152,24124357640,182158035324,75982813464,420752930416,-103732487442,160612483716,25511082216,42511253704,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r88,lpcde5efc658r202,lpcde5efc658r192],[20,13500538240,20628212740,308108901220,33909450960,151798362770,307412062160,-86443739535,133843736430,75202928,21259235180,6930437360,185175815680,5955886482,61814952660]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r88,lpcde5efc658r194,lpcde5efc658r195],[20,13500538240,20628212740,246293948560,33909450960,123629905320,151798362770,183782156840,-86443739535,133843736430,21259235180,128680269480,432435626320,3165950561,2865138849]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r88,lpcde5efc658r203],[4,2700107648,4125642548,48657166288,6781890192,30359672554,601623424,62084035856,-17288747907,26768747286,603108941,4251847036,2822370689,35230292864,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r88,lpcde5efc658r204,lpcde5efc658r192],[20,13500538240,20628212740,298945998940,33909450960,151798362770,289086257600,-86443739535,133843736430,533348042,21259235180,18384065210,221827424800,916290228,52652050380]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r88,lpcde5efc658r205,lpcde5efc658r192],[20,13500538240,20628212740,291092082700,33909450960,151798362770,307412062160,-86443739535,133843736430,926043854,21259235180,11184641990,185175815680,425420463,44798134140]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r201,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r189,lpcde5efc658r100],[4,2700107648,4125642548,61482412432,6781890192,3590925268,-17288747907,1206217882,4251847036,92647932314,159999988000,36186536460,60719345108,146927738604,13835320576]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r206,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r207,lpcde5efc658r200],[20,13500538240,20628212740,264334064940,33909450960,86437096510,65361266260,394197568560,151449952880,-86443739535,68482470170,75202928,21259235180,61814952660,5955886482]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r207,lpcde5efc658r202],[20,13500538240,20628212740,85657470480,91891088060,33909450960,59210454930,92587907840,307412062160,-86443739535,41255828590,75202928,21259235180,61814952660,5955886482]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r207,lpcde5efc658r203],[20,13500538240,20628212740,70767754275,151449952880,33909450960,59210454930,92587907840,307412062160,-86443739535,41255828590,3053146169,21259235180,2256087840,2977943241]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r199,lpcde5efc658r180,lpcde5efc658r207,lpcde5efc658r204],[20,13500538240,20628212740,92529647190,82728185780,33909450960,40884650370,110913712400,289086257600,-86443739535,22930024030,533348042,21259235180,52652050380,916290228]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r180,lpcde5efc658r207,lpcde5efc658r205],[24,16200645888,24753855288,129169410056,82535207488,40691341152,71052545916,111105489408,368894474592,-103732487442,49506994308,25929227912,25511082216,75982813464,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r11,lpcde5efc658r182,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r199,lpcde5efc658r162,lpcde5efc658r163],[4,2700107648,4125642548,7202609998,22351212028,36186536460,3590925268,60719345108,10890656632,60719345108,13835320576,-17288747907,1206217882,6781890192,4251847036]⟩]
private theorem lpcde5efc658k12:FQ.allOk 15 lpcde5efc658c12=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c13:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r209,lpcde5efc658r180],[4,2700107648,4125642548,12632074384,12663803844,6781890192,24521757160,12663802244,5837915394,74146214676,-17288747907,20930831892,18093268230,1206217882,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r209,lpcde5efc658r162,lpcde5efc658r163],[4,2700107648,4125642548,12632074384,12663803844,24521757160,12663802244,5837915394,74146214676,-17288747907,20930831892,18093268230,1206217882,6781890192,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r180,lpcde5efc658r200,lpcde5efc658r192],[20,13500538240,20628212740,353618876000,174433461080,188991171580,33909450960,151798362770,547151580000,-86443739535,133843736430,37601464,21259235180,5993487946,62942996580]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r206,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r193],[4,2700107648,4125642548,6781890192,12062178820,12470629828,30359672554,12663802244,13233695552,97099055584,-17288747907,26768747286,144993152292,4251847036,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r195],[4,2700107648,4125642548,12663802244,36186538060,6781890192,12062178820,408449408,30359672554,62084035856,-17288747907,26768747286,23168114044,4251847036,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r196],[44,29701184128,45382068028,194533007042,103115288224,402544862148,74600792112,333956398094,779421824976,-190176226977,294456220146,3618653646,98040929824,46770317396,9649743056]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r197],[12,8100322944,12376927644,10836830596,37991406732,109784962404,20345670576,24124357640,91079017662,186252107568,-51866243721,80306241858,69504342132,12755541108,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r198],[24,16200645888,24753855288,69922376472,75982813464,219569924808,40691341152,24124357640,182158035324,420752930416,-103732487442,160612483716,42511253704,25511082216,603108941]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r211,lpcde5efc658r202,lpcde5efc658r192],[20,13500538240,20628212740,303058537060,33909450960,5050364160,151798362770,307412062160,-86443739535,133843736430,185175815680,21259235180,75202928,5955886482,61814952660]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r180,lpcde5efc658r193],[4,2700107648,4125642548,71964623512,49204958876,12663802244,12470629828,6781890192,12062178820,30359672554,110332751136,-17288747907,26768747286,4251847036,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r194,lpcde5efc658r195],[20,13500538240,20628212740,203400525400,33909450960,80736482160,151798362770,42893423160,269569003160,-86443739535,133843736430,217968510520,21259235180,1021279403,5009810007]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r203],[44,29701184128,45382068028,194533007042,103115288224,402544862148,74600792112,333956398094,779421824976,-190176226977,294456220146,3618653646,98040929824,46770317396,9649743056]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r204,lpcde5efc658r192],[500,337513456000,515705318500,7302056285930,847736274000,299597217650,3794959069250,7205822518320,-2161093488375,3346093410750,6933524546,5588353463360,531480879500,23973951784,1513640035040]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r205,lpcde5efc658r192],[260,175506997120,268166765620,12027109310,3895322337580,440822862480,1973378716010,3996356808080,-1123768613955,1739968573590,6482306978,2407285603840,276370057340,5993487946,758324076080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r195],[4,2700107648,4125642548,12255352836,36594987468,6781890192,12062178820,30359672554,408449408,62084035856,-17288747907,26768747286,23168114044,4251847036,1206217882]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r162,lpcde5efc658r163],[100,67502691200,103141063700,227646803030,1638134383160,301554470500,914874686700,1188015732580,-403540868755,5735565784,211781338800,21552098374,2811983967420,169547254800,106296175900]⟩]
private theorem lpcde5efc658k13:FQ.allOk 15 lpcde5efc658c13=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c14:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180,lpcde5efc658r200],[20,13500538240,20628212740,364767720000,33909450960,17954626340,-86443739535,4597197964,828677768920,382114751580,303596725540,398714546500,918526611580,21259235180,1433891446]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180,lpcde5efc658r202],[20,13500538240,20628212740,307412062160,33909450960,17954626340,-86443739535,3880252241,799999940000,331928550970,303596725540,409468732345,846832039280,21259235180,2150837169]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180,lpcde5efc658r203],[20,13500538240,20628212740,307412062160,33909450960,17954626340,-86443739535,4597197964,799999940000,324759093740,303596725540,398714546500,832493124820,21259235180,1433891446]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180,lpcde5efc658r204],[40,27001076480,41256425480,600485209860,67818901920,35909252680,-172887479070,7760504482,1599999880000,649518187480,607193451080,804598550230,1664986249640,42518470360,716945723]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180,lpcde5efc658r205],[20,13500538240,20628212740,307412062160,33909450960,17954626340,-86443739535,4045701254,799999940000,330274060840,303596725540,406986997150,843523059020,21259235180,165449013]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r162,lpcde5efc658r163],[100,67502691200,103141063700,1364993337280,89773131700,-403540868755,5735565784,21552098374,3999999700000,1638134383160,1517983627700,2330537222310,4191143453020,169547254800,106296175900]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r180,lpcde5efc658r200,lpcde5efc658r192],[60,40501614720,61884638220,1057660503560,521044295400,569981631860,101728352880,455395088310,1639950681440,-259331218605,401531209290,150405856,63777705540,17942862374,189957033660]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r180,lpcde5efc658r196],[20,13500538240,20628212740,97470728225,4781217980,63319011220,182974937340,33909450960,151798362770,370731073380,-86443739535,133843736430,1809326823,21259235180,4221762587]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r202,lpcde5efc658r192],[60,40501614720,61884638220,909927640460,101728352880,18911238880,455395088310,922236186480,-259331218605,401531209290,150405856,555527447040,63777705540,17942862374,189957033660]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r180,lpcde5efc658r203],[20,13500538240,20628212740,97470728225,4781217980,63319011220,182974937340,33909450960,151798362770,370731073380,-86443739535,133843736430,1809326823,21259235180,4221762587]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r204,lpcde5efc658r192],[380,256510226560,391936042060,5613351203130,644279568240,269295032690,2884168892630,5481971933560,-1642431051165,2543030992170,6933524546,4236054992880,403925468420,17942862374,1203061213180]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r178,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r88,lpcde5efc658r180,lpcde5efc658r205,lpcde5efc658r192],[400,270010764800,412564254800,6125993810980,678189019200,66265384620,3035967255400,6148241243200,-1728874790700,2676874728600,12964613956,3703516313600,425184703600,8971431187,1266380224400]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r88,lpcde5efc658r162,lpcde5efc658r163],[120,81003229440,123769276440,133087524205,2224386440280,361865364600,1097849624040,1554931469340,-505801140880,2572259266,254137606560,32328147561,3245068170660,203456705760,127555411080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r212,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r180],[120,81003229440,123769276440,1767304594980,203456705760,107727758040,-505801140880,2572259266,32328147561,4799999640000,2224386440280,1821580353240,2785868617585,5546622504600,127555411080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r153,lpcde5efc658r178,lpcde5efc658r181,lpcde5efc658r212,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r162,lpcde5efc658r163],[120,81003229440,123769276440,1767304594980,107727758040,-505801140880,2572259266,32328147561,4799999640000,2224386440280,1821580353240,2785868617585,5546622504600,203456705760,127555411080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r213,lpcde5efc658r151,lpcde5efc658r176,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r214,lpcde5efc658r179,lpcde5efc658r215],[4,2700107648,4125642548,44916547642,113463246903,10834885011,6003361032,6781890192,1514704447,1721181765,25871015969,110000010600,-17233291151,897731317,4251847036]⟩]
private theorem lpcde5efc658k14:FQ.allOk 15 lpcde5efc658c14=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c15:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r213,lpcde5efc658r151,lpcde5efc658r177,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r179,lpcde5efc658r215],[12,8100322944,12376927644,170283706853,395846916329,9385764178,20345670576,26800772282,41516452023,37411889484,366352938528,-57758691241,1514704447,2693193951,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r185,lpcde5efc658r88,lpcde5efc658r215],[12,8100322944,12376927644,20345670576,222438644028,45959518108,59166295514,63825444296,174189923948,-104460360023,2412435764,48393519710,258625180488,305810040052,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r185,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r215],[12,8100322944,12376927644,112074164376,20345670576,10772775804,-104460360023,2412435764,258625180488,479999964000,222438644028,182158035324,283974886352,554662250460,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r214,lpcde5efc658r184,lpcde5efc658r191,lpcde5efc658r215],[4,2700107648,4125642548,17684818822,49204958876,12663802244,12470629828,6781890192,12062178820,30359672554,110332751136,-17288747907,26768747286,1206217882,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r214,lpcde5efc658r199,lpcde5efc658r215],[4,2700107648,4125642548,7202609998,22351212028,6781890192,36186536460,3590925268,60719345108,10890656632,60719345108,13835320576,-17288747907,1206217882,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r214,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r209,lpcde5efc658r215],[4,2700107648,4125642548,12632074384,12663803844,6781890192,24521757160,12663802244,5837915394,74146214676,-17288747907,20930831892,18093268230,1206217882,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r215],[100,67502691200,103141063700,227646803030,169547254800,1638134383160,301554470500,914874686700,1188015732580,-403540868755,5735565784,211781338800,21552098374,2811983967420,106296175900]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r215],[100,67502691200,103141063700,1364993337280,169547254800,89773131700,-403540868755,5735565784,21552098374,3999999700000,1638134383160,1517983627700,2330537222310,4191143453020,106296175900]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r88,lpcde5efc658r215],[120,81003229440,123769276440,133087524205,203456705760,2224386440280,361865364600,1097849624040,1554931469340,-505801140880,2572259266,254137606560,32328147561,3245068170660,127555411080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r214,lpcde5efc658r181,lpcde5efc658r212,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r215],[120,81003229440,123769276440,1767304594980,203456705760,107727758040,-505801140880,2572259266,32328147561,4799999640000,2224386440280,1821580353240,2785868617585,5546622504600,127555411080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r176,lpcde5efc658r177,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r216,lpcde5efc658r179,lpcde5efc658r215],[4,2700107648,4125642548,35911506094,101456524839,19839926559,6781890192,1514704447,6003361032,1721181765,16865974421,110000010600,17233291151,897731317,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r213,lpcde5efc658r151,lpcde5efc658r177,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r179,lpcde5efc658r215],[12,8100322944,12376927644,170283706853,395846916329,9385764178,20345670576,26800772282,41516452023,37411889484,366352938528,57758691241,1514704447,2693193951,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r183,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r185,lpcde5efc658r88,lpcde5efc658r215],[12,8100322944,12376927644,20345670576,222438644028,45959518108,59166295514,63825444296,174189923948,104460360023,2412435764,48393519710,258625180488,305810040052,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r185,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r215],[12,8100322944,12376927644,112074164376,20345670576,10772775804,104460360023,2412435764,258625180488,479999964000,222438644028,182158035324,283974886352,554662250460,12755541108]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r175,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r157,lpcde5efc658r216,lpcde5efc658r184,lpcde5efc658r191,lpcde5efc658r215],[4,2700107648,4125642548,17684818822,49204958876,12663802244,12470629828,6781890192,12062178820,30359672554,110332751136,17288747907,26768747286,1206217882,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r216,lpcde5efc658r199,lpcde5efc658r215],[4,2700107648,4125642548,7202609998,22351212028,6781890192,36186536460,3590925268,60719345108,10890656632,60719345108,13835320576,17288747907,1206217882,4251847036]⟩]
private theorem lpcde5efc658k15:FQ.allOk 15 lpcde5efc658c15=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c16:List FQ.C:=[⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r35,lpcde5efc658r102,lpcde5efc658r151,lpcde5efc658r165,lpcde5efc658r168,lpcde5efc658r156,lpcde5efc658r157,lpcde5efc658r216,lpcde5efc658r184,lpcde5efc658r190,lpcde5efc658r209,lpcde5efc658r215],[4,2700107648,4125642548,12632074384,12663803844,6781890192,24521757160,12663802244,5837915394,74146214676,17288747907,20930831892,18093268230,1206217882,4251847036]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r210,lpcde5efc658r88,lpcde5efc658r215],[100,67502691200,103141063700,227646803030,169547254800,1638134383160,301554470500,914874686700,1188015732580,403540868755,5735565784,211781338800,21552098374,2811983967420,106296175900]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r210,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r215],[100,67502691200,103141063700,1364993337280,169547254800,89773131700,403540868755,5735565784,21552098374,3999999700000,1638134383160,1517983627700,2330537222310,4191143453020,106296175900]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r208,lpcde5efc658r151,lpcde5efc658r182,lpcde5efc658r165,lpcde5efc658r155,lpcde5efc658r168,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r184,lpcde5efc658r212,lpcde5efc658r88,lpcde5efc658r215],[120,81003229440,123769276440,133087524205,203456705760,2224386440280,361865364600,1097849624040,1554931469340,505801140880,2572259266,254137606560,32328147561,3245068170660,127555411080]⟩,⟨[lpcde5efc658r149,lpcde5efc658r150,lpcde5efc658r164,lpcde5efc658r11,lpcde5efc658r151,lpcde5efc658r153,lpcde5efc658r216,lpcde5efc658r181,lpcde5efc658r212,lpcde5efc658r63,lpcde5efc658r186,lpcde5efc658r187,lpcde5efc658r188,lpcde5efc658r189,lpcde5efc658r215],[120,81003229440,123769276440,1767304594980,203456705760,107727758040,505801140880,2572259266,32328147561,4799999640000,2224386440280,1821580353240,2785868617585,5546622504600,127555411080]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r175,lpcde5efc658r219,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r166,lpcde5efc658r221,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r223,lpcde5efc658r224],[1,1031410637,28128778606,9443902310,9455409261,11503431,11503431,1695472548,603108941,897731317,15179836277,675026912,20554293428,15330244689,15191339708,1062961759]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r221,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r223,lpcde5efc658r226],[4,4125642548,62132292836,12653226072,12653226072,6781890192,2412435764,5471389616,3590925268,48066104956,2700107648,107431598408,61320978756,1100043949,73372571180,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r223,lpcde5efc658r227,lpcde5efc658r228,lpcde5efc658r226],[4,4125642548,62132292836,12653226072,12653226072,6781890192,2412435764,5471389616,3590925268,48066104956,61320978756,1100043949,73372571180,107431598408,-2700107648,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r223,lpcde5efc658r229,lpcde5efc658r230,lpcde5efc658r226],[12,12376927644,186396878508,37959678216,37959678216,20345670576,7237307292,16414168848,10772775804,144198314868,183962936268,3300131847,220117713540,-319594687576,2700107648,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r223,lpcde5efc658r231,lpcde5efc658r232,lpcde5efc658r226],[4,4125642548,62132292836,12653226072,12653226072,6781890192,2412435764,5471389616,3590925268,48066104956,61320978756,1100043949,73372571180,104731490760,2700107648,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r221,lpcde5efc658r222,lpcde5efc658r233,lpcde5efc658r234,lpcde5efc658r235,lpcde5efc658r236,lpcde5efc658r161,lpcde5efc658r226],[2,87945252140,4744959777,3390945096,1206217882,16601901904,1795462634,10166845382,1350053824,50853309510,4744959777,19656771976,15447860355,240804655,2062821274,2125923518]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r237,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r239,lpcde5efc658r240,lpcde5efc658r241,lpcde5efc658r242],[2,1350053824,18979846148,33592749583,5226569087,5226569087,3390945096,1206217882,1795462634,15179836277,11680643230,1100043949,21506449313,21006825800,2062821274,2125923518]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r240,lpcde5efc658r243,lpcde5efc658r244,lpcde5efc658r245,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r246],[4,2700107648,4125642548,74183885260,12653226072,12653226072,6781890192,2412435764,3590925268,42013651600,1100043949,4251847036,134693549936,109387083712,60719345108,61320978756]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r240,lpcde5efc658r243,lpcde5efc658r244,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r247],[4,2700107648,4125642548,134693549936,74183885260,12653226072,12653226072,6781890192,2412435764,3590925268,42013651600,1100043949,4251847036,109387083712,60719345108,73372571180]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r222,lpcde5efc658r240,lpcde5efc658r248,lpcde5efc658r249,lpcde5efc658r250,lpcde5efc658r187,lpcde5efc658r251],[4,2700107648,4125642548,25306466224,183570968972,12653226072,12653226072,6781890192,2412435764,109387083712,42013651600,1100043949,4251847036,73372571180,53537494572,3590925268]⟩]
private theorem lpcde5efc658k16:FQ.allOk 15 lpcde5efc658c16=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c17:List FQ.C:=[⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r221,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r253,lpcde5efc658r254,lpcde5efc658r224],[4,4125642548,54655494696,36825826612,27327740308,27327740308,6781890192,2412435764,3590925268,71351283016,44023542708,2700107648,48733541464,6665484060,4185454031,44023542708,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r221,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r254,lpcde5efc658r226],[12,12376927644,92615201072,181828762852,71351283016,81983220924,81983220924,20345670576,7237307292,10772775804,60719345108,8100322944,146200624392,91347735196,25311903201,132070628124,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r254,lpcde5efc658r227,lpcde5efc658r228,lpcde5efc658r226],[12,12376927644,92615201072,181828762852,71351283016,81983220924,81983220924,20345670576,7237307292,10772775804,60719345108,91347735196,25311903201,132070628124,146200624392,-8100322944,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r254,lpcde5efc658r229,lpcde5efc658r230,lpcde5efc658r226],[12,12376927644,92615201072,181828762852,71351283016,81983220924,81983220924,20345670576,7237307292,10772775804,60719345108,91347735196,25311903201,132070628124,-143500516744,2700107648,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r178,lpcde5efc658r254,lpcde5efc658r231,lpcde5efc658r232,lpcde5efc658r226],[12,12376927644,92615201072,181828762852,71351283016,81983220924,81983220924,20345670576,7237307292,10772775804,60719345108,91347735196,25311903201,132070628124,138100301448,8100322944,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r208,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r153,lpcde5efc658r256,lpcde5efc658r166,lpcde5efc658r252,lpcde5efc658r221,lpcde5efc658r222,lpcde5efc658r234,lpcde5efc658r235,lpcde5efc658r257,lpcde5efc658r216,lpcde5efc658r226],[4,4125642548,28616041800,141463569212,6781890192,3590925268,2412435764,53482037816,2412435764,2700107648,104105514420,39313543952,11756058100,66908907384,10051440615,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r208,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r153,lpcde5efc658r256,lpcde5efc658r166,lpcde5efc658r252,lpcde5efc658r221,lpcde5efc658r222,lpcde5efc658r234,lpcde5efc658r235,lpcde5efc658r257,lpcde5efc658r258,lpcde5efc658r226],[4,4125642548,28616041800,141463569212,6781890192,3590925268,2412435764,53482037816,2412435764,2700107648,104105514420,39313543952,11756058100,66908907384,10051440615,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r208,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r153,lpcde5efc658r256,lpcde5efc658r166,lpcde5efc658r252,lpcde5efc658r221,lpcde5efc658r222,lpcde5efc658r234,lpcde5efc658r235,lpcde5efc658r257,lpcde5efc658r259,lpcde5efc658r226],[4,4125642548,28616041800,141463569212,6781890192,3590925268,2412435764,53482037816,2412435764,2700107648,104105514420,39313543952,11756058100,66908907384,10051440615,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r161,lpcde5efc658r260,lpcde5efc658r261,lpcde5efc658r244],[2,1350053824,2735694808,28330451610,5226569087,5226569087,3390945096,1206217882,1795462634,26768747286,52365745380,27924794570,1100043949,2062821274,18343142795,18343142795,2125923518]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r262,lpcde5efc658r260,lpcde5efc658r263,lpcde5efc658r249],[2,1350053824,2735694808,28330451610,5226569087,5226569087,3390945096,1206217882,1795462634,26768747286,52365745380,27924794570,1100043949,2062821274,18343142795,18343142795,2125923518]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r240,lpcde5efc658r262,lpcde5efc658r260,lpcde5efc658r264,lpcde5efc658r249],[2,1350053824,2735694808,28330451610,5226569087,5226569087,3390945096,1206217882,1795462634,26768747286,27924794570,1100043949,21006825800,2062821274,18343142795,18343142795,2125923518]⟩,⟨[lpcde5efc658r217,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r237,lpcde5efc658r221,lpcde5efc658r222,lpcde5efc658r265,lpcde5efc658r238,lpcde5efc658r239,lpcde5efc658r266,lpcde5efc658r227,lpcde5efc658r267,lpcde5efc658r260],[2,42410697201,3390945096,1206217882,1795462634,1343950912,12712398187,1350053824,30660489378,-10453138174,6326613036,11344550783,2062821274,5601901264,2125923518,6314668310]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r35,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r268,lpcde5efc658r269,lpcde5efc658r214,lpcde5efc658r161,lpcde5efc658r226],[12,8100322944,575632429974,173464542232,173464542232,20345670576,7237307292,10772775804,351275831010,177811288778,229581622756,183962936268,228703303270,-177811288778,71052563855,12376927644,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r35,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r243,lpcde5efc658r244,lpcde5efc658r270,lpcde5efc658r271,lpcde5efc658r272],[24,16200645888,24753855288,795642282392,346929084464,346929084464,40691341152,14474614584,364316070648,459163245512,367925872536,-355622577556,27753476075,25511082216,21545551608,355622577556,457406606540]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r162,lpcde5efc658r269,lpcde5efc658r243,lpcde5efc658r244,lpcde5efc658r88,lpcde5efc658r270,lpcde5efc658r271,lpcde5efc658r273],[8,5400215296,8251285096,122641957512,224287126952,13563780384,4824871528,121438690216,37411387016,-60719345108,23706537211,8503694072,319999976000,7181850536,60719345108,136638701540]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r153,lpcde5efc658r256,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r243,lpcde5efc658r244,lpcde5efc658r63,lpcde5efc658r274,lpcde5efc658r187,lpcde5efc658r247],[4,2700107648,4125642548,285978886132,6781890192,3590925268,2412435764,248620831340,66908907384,175831466368,-10051440615,4251847036,-88620843340,64496471620,60719345108,184887416820]⟩]
private theorem lpcde5efc658k17:FQ.allOk 16 lpcde5efc658c17=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c18:List FQ.C:=[⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r275,lpcde5efc658r161,lpcde5efc658r276],[4,2700107648,54655494696,36825826612,27327740308,27327740308,6781890192,2412435764,3590925268,71351283016,44023542708,46033433816,6665484060,-44023542708,8437301067,4125642548,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r35,lpcde5efc658r40,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r162,lpcde5efc658r277,lpcde5efc658r269,lpcde5efc658r248,lpcde5efc658r249,lpcde5efc658r278,lpcde5efc658r279],[4,2700107648,4125642548,13163737408,56071781738,6781890192,2412435764,3590925268,122341140688,61020161932,136098454002,28035890869,-89056052801,19518390950,4251847036,89356869625,42908058410]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r248,lpcde5efc658r249,lpcde5efc658r250,lpcde5efc658r187,lpcde5efc658r280],[4,2700107648,4125642548,37959692296,272143551476,6781890192,2412435764,3590925268,159999988000,37959678216,117933008032,-5226569087,4251847036,136638701540,60719345108,37959678216]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r248,lpcde5efc658r249,lpcde5efc658r187,lpcde5efc658r281],[4,2700107648,4125642548,10631951988,80849369320,27327740308,27327740308,6781890192,2412435764,3590925268,46033433816,50689026768,-44023542708,8437301067,4251847036,60719345108,44023542708]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r208,lpcde5efc658r35,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r153,lpcde5efc658r256,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r248,lpcde5efc658r249,lpcde5efc658r187,lpcde5efc658r282],[4,2700107648,4125642548,427764787028,340100211588,176285418780,176285418780,6781890192,3590925268,2412435764,417521261592,27138416828,-229767456596,78091268775,4251847036,60719345108,232179892360]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r225,lpcde5efc658r166,lpcde5efc658r162,lpcde5efc658r269,lpcde5efc658r248,lpcde5efc658r249,lpcde5efc658r270,lpcde5efc658r271],[4,2700107648,4125642548,61320978756,30160342552,27327740308,27327740308,6781890192,2412435764,10030318340,50689026768,46033433816,-44023542708,8437301067,4251847036,3590925268,44023542708]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r288,lpcde5efc658r289],[84,56702260608,142419694032,4345831436812,14150252589336,11799466115024,-2335274508627,86638493508,222551655780,89288787756,6746330269588,5795919959056,3359999748000,679184074452,814797192492,171890504736]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r290,lpcde5efc658r291],[48,32401291776,81382682304,620938666768,1916679879324,1853768910776,-374145885207,49507710576,10772775804,51022164432,1410654290860,2031558674116,1919999856000,620904383256,18176453364,814797192492]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r240,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r284,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r288,lpcde5efc658r292],[4,2700107648,227940480148,12062178820,6781890192,42013651600,4125642548,2412435764,16325529287,4251847036,73383157576,85853787404,159999988000,48712623044,6058817788,182705824056]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r284,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r293,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r294],[4,2700107648,227940480148,6781890192,182705824056,407425299712,4125642548,2412435764,-29350926727,4251847036,73383157576,6058817788,451265435516,159999988000,48712623044,170643645236]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r293,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r295],[12,8100322944,20345670576,227940480148,548117472168,310513978544,-88052780181,12376927644,7237307292,12755541108,448089952876,18176453364,214093905808,479999964000,146137869132,171890504736]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r296,lpcde5efc658r297],[4,2700107648,6781890192,1514704447,67324339788,6003361032,54020373664,8765871241,4125642548,897731317,4251847036,48712623044,92675648212,51742031938,175603168623,103996649568]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r298,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r1],[12,8100322944,20345670576,7237307292,64496471620,200726722152,269508512624,-30154321845,12376927644,12755541108,255696715180,10772775804,423380135920,479999964000,160612483716,81415250484]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r286,lpcde5efc658r298,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r299,lpcde5efc658r296],[4,2700107648,6781890192,73974204828,12653226072,37959678216,67320103744,-5226569087,4125642548,4251847036,3590925268,60719345108,86025783172,53537494572,2412435764,148158090088]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r300,lpcde5efc658r301,lpcde5efc658r292],[232,156606243584,393349631136,707538673292,5317477775980,1760861008132,5958513809064,1567920083185,239287267784,210664466968,246607128088,3962521528020,1415077346584,778281865948,634384202328,21571132425980]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r302,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r187,lpcde5efc658r291],[32,21600861184,2340085298660,54255121536,12117635576,3620085202660,48026888256,897263166668,4021215655984,-1051451988407,33005140384,7181850536,34014776288,1286964151020,413936255504,3654342636796]⟩]
private theorem lpcde5efc658k18:FQ.allOk 16 lpcde5efc658c18=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c19:List FQ.C:=[⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r300,lpcde5efc658r292],[512,345613778944,868081944576,1091145335884,13955468075828,1665693378764,8709134162328,1794978893849,528082246144,114909608576,544236420608,4440689416296,6524530388172,6622980088064,897263166668,23181465978052]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r302,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r187,lpcde5efc658r304,lpcde5efc658r291],[32,21600861184,2933849441884,54255121536,4213849345884,35909252680,1091145335884,4772509061696,-1302892926609,33005140384,7181850536,34014776288,1505081591388,413936255504,12117635576,4757047474212]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r292,lpcde5efc658r305],[2,1350053824,54989072522,113970240074,3390945096,6031089410,33069004620,6654992291,2062821274,1206217882,2125923518,18297493734,79999994000,18297493734,85321822618,3029408894]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r292,lpcde5efc658r306],[2,1350053824,59813944050,18679027396,3390945096,1206217882,1206217882,23419261564,3036338645,2062821274,2125923518,27947236790,79999994000,30359672554,32248235810,1795462634]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r225,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r302,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r291,lpcde5efc658r307],[16,10800430592,97572523480,27127560768,6058817788,206968127752,737572475480,24013444128,234137558164,1152631727312,-257608462741,16502570192,3590925268,17007388144,754701192548,428988050340]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r225,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r88,lpcde5efc658r292,lpcde5efc658r307,lpcde5efc658r308],[4,2700107648,108278828835,6781890192,1514704447,51742031938,6003361032,54020373664,8765871241,4125642548,897731317,4251847036,159999988000,103996649568,116036962832,67324339788]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r225,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r88,lpcde5efc658r292,lpcde5efc658r309],[4,2700107648,116036962832,108278828835,6781890192,1514704447,51742031938,6003361032,54020373664,8765871241,4125642548,897731317,4251847036,159999988000,103996649568,48712623044]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r310,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r311,lpcde5efc658r291],[2,1350053824,3390945096,15179836277,28035890869,77078607538,-11886270201,2062821274,13384373643,28035890869,2125923518,86732271116,145127834539,51964103131,1206217882,37091942630]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r240,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r312,lpcde5efc658r284,lpcde5efc658r286,lpcde5efc658r287,lpcde5efc658r143,lpcde5efc658r88,lpcde5efc658r292],[4,2700107648,61482412432,12062178820,6781890192,30359672554,42013651600,4125642548,26768747286,1206217882,4263350467,4251847036,61320978756,73791608584,159999988000,86208393496]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r312,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r280],[4,2700107648,246208395576,61482412432,6781890192,30359672554,86208393496,214430438592,-17288747907,4125642548,26768747286,1206217882,4251847036,184887416820,159999988000,74146214676]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r313,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r314,lpcde5efc658r315],[124,83703337088,210238595952,941149849174,1441411166384,3515673604098,8333770407796,-1332943078397,127894918988,829831165866,2344754167398,131807258116,1885214992346,3518588461616,117091943670,159398378656]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r313,lpcde5efc658r286,lpcde5efc658r88,lpcde5efc658r281,lpcde5efc658r316],[12,8100322944,47324234728,336430690428,20345670576,91079017662,-22759666892,80521621016,-15679707261,12376927644,80306241858,136638701540,12755541108,479999964000,159398368432,7237307292]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r313,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r282,lpcde5efc658r317],[4,2700107648,126759723248,6781890192,30359672554,49135286158,140284223916,-17288747907,4125642548,26768747286,69711762746,4251847036,73668094806,192638643408,8514297768,1206217882]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r153,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r312,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r63,lpcde5efc658r274,lpcde5efc658r187],[4,2700107648,307690808008,6781890192,3590925268,246208395576,86208393496,214430438592,-17288747907,4125642548,1206217882,4251847036,184887416820,-86208407576,74146214676,60719345108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r162,lpcde5efc658r269,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r282,lpcde5efc658r318,lpcde5efc658r88,lpcde5efc658r286,lpcde5efc658r292],[16,10800430592,491213564752,11868996180,27127560768,121438690216,4469870424,-86262238412,69279450849,16502570192,107074989144,26144526952,4824871528,762641909512,17007388144,553737769908]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r184,lpcde5efc658r319,lpcde5efc658r320,lpcde5efc658r286],[12,8100322944,280020187304,67053659220,20345670576,91079017662,547053623220,243833620172,657902434572,466511343256,-88052780181,12376927644,80306241858,109784962404,7237307292,12755541108]⟩]
private theorem lpcde5efc658k19:FQ.allOk 16 lpcde5efc658c19=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c20:List FQ.C:=[⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r35,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r252,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r285,lpcde5efc658r226,lpcde5efc658r287,lpcde5efc658r322],[12,8100322944,12376927644,210994376468,123177881692,20345670576,48712623044,174417003696,387547042812,160570429356,203467025640,88052780181,7237307292,12755541108,394566476424,18176453364]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r226,lpcde5efc658r287,lpcde5efc658r323],[28,18900753536,28879497836,102028325120,47473231344,16887050348,124920820668,416918063584,177961396397,323822093751,144540257937,229894163114,70360084305,29762929252,207177234453,25136476876]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r285,lpcde5efc658r226,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r187],[4,2700107648,4125642548,150702512688,4282179267,6781890192,1514704447,34665549856,110000010600,123351473376,17233291151,897731317,4251847036,48712623044,159999988000,51742031938]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r225,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r302,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r285,lpcde5efc658r226,lpcde5efc658r303,lpcde5efc658r324],[32,21600861184,33005140384,2340085298660,54255121536,12117635576,413936255504,3620085202660,48026888256,897263166668,4021215655984,1051451988407,7181850536,34014776288,1286964151020,3654342636796]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r225,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r325,lpcde5efc658r285,lpcde5efc658r226,lpcde5efc658r88,lpcde5efc658r271,lpcde5efc658r326],[8,5400215296,8251285096,134648679576,216557657670,13563780384,3029408894,103484063876,-36705900980,10615501240,29709898243,1795462634,8503694072,319999976000,48712623044,256705922180]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r35,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r184,lpcde5efc658r312,lpcde5efc658r226,lpcde5efc658r287],[4,2700107648,4125642548,163131109578,2776487326,6781890192,30359672554,15440289570,9285691494,76922702002,60585034588,17288747907,26768747286,1206217882,4251847036,45880689186]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r184,lpcde5efc658r313,lpcde5efc658r310,lpcde5efc658r312,lpcde5efc658r226,lpcde5efc658r303],[4,2700107648,4125642548,174919384100,6781890192,30359672554,144478982556,49135286158,140284223916,17288747907,26768747286,21552101894,15521005444,1206217882,4251847036,73668094806]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r184,lpcde5efc658r327,lpcde5efc658r318,lpcde5efc658r88,lpcde5efc658r226],[12,8100322944,12376927644,55200672058,18705944742,20345670576,91079017662,128630244870,330998253408,273516482136,51866243721,80306241858,55949011766,3618653646,608322048686,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r259,lpcde5efc658r184,lpcde5efc658r319,lpcde5efc658r320,lpcde5efc658r226],[12,8100322944,12376927644,280020187304,67053659220,20345670576,91079017662,547053623220,243833620172,657902434572,466511343256,88052780181,80306241858,109784962404,7237307292,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r240,lpcde5efc658r328,lpcde5efc658r285,lpcde5efc658r226],[12,8100322944,12376927644,51356366788,218747216901,20345670576,4544113341,51742031938,257642711038,107026058462,287346226544,42653805256,272629174040,51699873453,2693193951,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r240,lpcde5efc658r328,lpcde5efc658r184,lpcde5efc658r313,lpcde5efc658r312,lpcde5efc658r226],[4,2700107648,4125642548,48803903020,12370349228,36448264816,6781890192,30359672554,24579254556,49112063204,91172160712,17288747907,26768747286,12517075736,1206217882,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r255,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r328,lpcde5efc658r184,lpcde5efc658r327,lpcde5efc658r318,lpcde5efc658r88,lpcde5efc658r226],[12,8100322944,12376927644,55200672058,18705944742,20345670576,91079017662,128630244870,330998253408,273516482136,51866243721,80306241858,55949011766,3618653646,608322048686,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r328,lpcde5efc658r184,lpcde5efc658r319,lpcde5efc658r320,lpcde5efc658r226],[12,8100322944,12376927644,280020187304,67053659220,20345670576,91079017662,547053623220,243833620172,657902434572,466511343256,88052780181,80306241858,109784962404,7237307292,12755541108]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r329,lpcde5efc658r228,lpcde5efc658r276,lpcde5efc658r330],[4,4125642548,54655494696,36825826612,27327740308,27327740308,6781890192,2412435764,3590925268,71351283016,44023542708,6665484060,-44023542708,-48733541464,-2700107648,4251847036,8437301067]⟩,⟨[lpcde5efc658r217,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r329,lpcde5efc658r228,lpcde5efc658r276,lpcde5efc658r331,lpcde5efc658r161],[4,54655494696,36825826612,27327740308,27327740308,6781890192,2412435764,3590925268,71351283016,44023542708,6665484060,-44023542708,-48733541464,-2700107648,4251847036,8437301067,4125642548]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r329,lpcde5efc658r228,lpcde5efc658r276,lpcde5efc658r332,lpcde5efc658r285],[12,12376927644,51356366788,218747216901,20345670576,4544113341,51742031938,257642711038,107026058462,287346226544,42653805256,264528851096,-8100322944,12755541108,51699873453,2693193951]⟩]
private theorem lpcde5efc658k20:FQ.allOk 16 lpcde5efc658c20=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c21:List FQ.C:=[⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r329,lpcde5efc658r228,lpcde5efc658r276,lpcde5efc658r332,lpcde5efc658r184,lpcde5efc658r313,lpcde5efc658r312],[4,4125642548,48803903020,12370349228,36448264816,6781890192,30359672554,24579254556,49112063204,88472053064,-2700107648,4251847036,17288747907,26768747286,12517075736,1206217882]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r166,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r302,lpcde5efc658r329,lpcde5efc658r228,lpcde5efc658r276,lpcde5efc658r332,lpcde5efc658r184,lpcde5efc658r318],[4,4125642548,37049894608,6781890192,24737041192,11245262724,49713696852,-12062178820,30791346516,18320716688,88472053064,-2700107648,4251847036,17288747907,21146115924,1206217882]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r35,lpcde5efc658r160,lpcde5efc658r165,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r329,lpcde5efc658r228,lpcde5efc658r276,lpcde5efc658r332,lpcde5efc658r184,lpcde5efc658r319,lpcde5efc658r320],[12,12376927644,280020187304,67053659220,20345670576,91079017662,547053623220,243833620172,657902434572,458411020312,-8100322944,12755541108,88052780181,80306241858,109784962404,7237307292]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r269,lpcde5efc658r229,lpcde5efc658r230,lpcde5efc658r276,lpcde5efc658r333],[12,12376927644,163966484088,110477479836,81983220924,81983220924,20345670576,7237307292,10772775804,214053849048,132070628124,19996452180,-132070628124,-143500516744,2700107648,12755541108,25311903201]⟩,⟨[lpcde5efc658r217,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r229,lpcde5efc658r230,lpcde5efc658r276,lpcde5efc658r334,lpcde5efc658r161],[144,2310264896888,1941987728064,264604857690,264604857690,244148046912,86847687504,129273309648,728632141296,102709661672,-420503156280,993236998986,195843914800,32401291776,153066493296,-55854058287,148523131728]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r165,lpcde5efc658r252,lpcde5efc658r222,lpcde5efc658r283,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r229,lpcde5efc658r230,lpcde5efc658r276,lpcde5efc658r335],[12,12376927644,69310993128,49075997988,20345670576,7237307292,10772775804,53537494572,184028743044,62139492612,140118290556,60608431596,152319350168,2700107648,12755541108,30154321845]⟩,⟨[lpcde5efc658r217,lpcde5efc658r218,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r35,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r277,lpcde5efc658r269,lpcde5efc658r321,lpcde5efc658r231,lpcde5efc658r232,lpcde5efc658r276],[6,6188463822,93907905374,77063280856,21824540938,17606144501,13753270021,10172835288,3618653646,5386387902,30359672554,1926437240,-32286109794,42186505335,1551742188,4050161472,6377770554]⟩]
private theorem lpcde5efc658k21:FQ.allOk 16 lpcde5efc658c21=true:=by decide +kernel
@[reducible] private noncomputable def lpcde5efc658c22:List FQ.C:=[⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r161,lpcde5efc658r336,lpcde5efc658r337,lpcde5efc658r244],[4,2700107648,54655494696,36825826612,10453138174,10453138174,6781890192,2412435764,3590925268,71351283016,44023542708,46033433816,6665484060,16874602134,4125642548,11005885677,11005885677,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r262,lpcde5efc658r336,lpcde5efc658r338,lpcde5efc658r249],[4,2700107648,54655494696,36825826612,10453138174,10453138174,6781890192,2412435764,3590925268,71351283016,44023542708,46033433816,6665484060,16874602134,4125642548,11005885677,11005885677,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r162,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r262,lpcde5efc658r336,lpcde5efc658r339,lpcde5efc658r249],[4,2700107648,54655494696,36825826612,10453138174,10453138174,6781890192,2412435764,3590925268,71351283016,44023542708,46033433816,6665484060,16874602134,4125642548,11005885677,11005885677,4251847036]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r252,lpcde5efc658r167,lpcde5efc658r237,lpcde5efc658r238,lpcde5efc658r239,lpcde5efc658r340,lpcde5efc658r240,lpcde5efc658r336,lpcde5efc658r242],[1,675026912,15330244689,14224356191,1407802803,1407802803,1695472548,603108941,897731317,4125642548,2410963481,195972576,2327063404,10467444812,1031410637,2252127804,1031410637,1062961759]⟩,⟨[lpcde5efc658r217,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r40,lpcde5efc658r220,lpcde5efc658r160,lpcde5efc658r152,lpcde5efc658r153,lpcde5efc658r154,lpcde5efc658r252,lpcde5efc658r221,lpcde5efc658r222,lpcde5efc658r238,lpcde5efc658r161,lpcde5efc658r340,lpcde5efc658r227,lpcde5efc658r341,lpcde5efc658r336],[4,54655494696,36825826612,10453138174,10453138174,6781890192,2412435764,3590925268,71351283016,44023542708,2700107648,6665484060,16874602134,1623450943,2502191605,48733541464,4251847036,11005885677]⟩,⟨[lpcde5efc658r217,lpcde5efc658r150,lpcde5efc658r174,lpcde5efc658r11,lpcde5efc658r160,lpcde5efc658r256,lpcde5efc658r342,lpcde5efc658r269,lpcde5efc658r240,lpcde5efc658r284,lpcde5efc658r161,lpcde5efc658r285,lpcde5efc658r286,lpcde5efc658r303,lpcde5efc658r88,lpcde5efc658r187,lpcde5efc658r343],[4,2700107648,324030261968,108278828835,6781890192,1514704447,103996649568,110000010600,262013672800,-17233291151,4125642548,897731317,4251847036,256705922180,159999988000,51742031938,103996649568]⟩]
private theorem lpcde5efc658k22:FQ.allOk 17 lpcde5efc658c22=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x217tr1:MixRules62 .psi 256 ⟨28035890869,28035890869,-39999997000,5226569087,19443186744,-24669755431,-4263350467,0,675026912,40000000120,603108941,897731317,-10503412900,1695472548,1031410637,0,0⟩ 1062961759:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcde5efc658k10 0 ζ h.q.hc h.q.hi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcde5efc658k10 1 ζ h.q.hc h.q.hi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcde5efc658k6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.pay.floor av ezr erz z0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.pay.floor av ezr erz z0x0 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz av ezr erz z0x0 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr av ezr erz z0x0 d0x0 d2x1 d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 4 ζ h.q.hc h.q.hL h.cz h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 5 ζ h.q.hc h.q.hL h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 7 ζ h.q.hc h.q.hL h.q.hi h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz z0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut ezr erz z0x0 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.limit ut erz z0x0 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d3x0)
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases h.zero67 with d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 1 ζ h.q.hc h.q.hL h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 4 ζ h.q.hc h.q.hL h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 5 ζ h.q.hc h.q.hL h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d4x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 1 ζ h.q.hc h.q.hL h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 6 ζ h.q.hc h.q.hL h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 7 ζ h.q.hc h.q.hL h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 5 ζ h.q.hc h.q.hL h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x1 d3x0 d4x0 d6x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 1 ζ h.q.hc h.q.hL h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
        ·rcases h.zero67plus with d6x0|d6x0|d6x0|d6x0|⟨d6x0,d6x1⟩|d6x0|d6x0|d6x0
         ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d6x0)
         ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 8 ζ h.q.hc h.q.hL h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k11 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 1 ζ h.q.hc h.q.hL h.q.hr h.cz ut ez erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x1 d4x0 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 9 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x1 d3x0 d4x0 d4x1 d4x5 vr vw
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 10 ζ h.q.hc h.q.hL h.q.he.1 h.cz ut ezr erz hz.hw z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut ezr erz z0x0 d1x0 d1x2 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 3 ζ h.q.hc h.q.hL h.cz h.limit re ut ez erz hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 4 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit re ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 8 ζ h.q.hc h.q.hL h.q.hr h.cz re ut erz z0x0 d1x0 d2x0 d3x1 d4x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 10 ζ h.q.hc h.q.hL h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 12 ζ h.q.hc h.q.hL h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 10 ζ h.q.hc h.q.hL h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 15 ζ h.q.hc h.q.hL h.q.he.2 h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 0 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 1 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 3 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 5 ζ h.q.hc h.q.hL h.q.hi h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 3 ζ h.q.hc h.q.hL h.cz h.limit re ut ez erz hz.hw z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 4 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit re ut erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 8 ζ h.q.hc h.q.hL h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 10 ζ h.q.hc h.q.hL h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lpcde5efc658k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 11 ζ h.q.hc h.q.hL h.q.hr h.cz re ut erz z0x0 d1x0 d1x3 d2x0 d3x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 14 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.cz h.limit ut ez erz z0x0 d1x0 d2x0 d3x1 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz ut erz z0x0 d1x0 d1x3 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k13 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d2x0 d3x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 12 ζ h.q.hc h.q.hL h.q.he.2 h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1 d3x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 13 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 14 ζ h.q.hc h.q.hL h.q.hi h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1 d3x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcde5efc658k6 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.floor ez ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.cz av ez ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 1 ζ h.q.hc h.q.hL h.cz h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 6 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 7 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 8 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 9 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lpcde5efc658k6 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.pay.floor av ez ezr erz z0x0 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.cz av ez ezr erz z0x0 d0x0 d2x1 d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 12 ζ h.q.hc h.q.hL h.cz h.limit re ut ue ez z0x0 d0x0 d1x0 d1x1 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 13 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x1 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.cz h.limit ut erz z0x0 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz ut ez ezr erz z0x0 d1x0 d1x2 d1x3 d2x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 1 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 3 ζ h.q.hc h.q.hL h.q.he.2 h.cz h.limit ut ue ez z0x0 d0x0 d1x0 d1x3 d2x0 d3x1
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 z0x0 d0x0 d1x3 d2x0 d2x1 d2x5 ve vr d3x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcde5efc658k10 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcde5efc658k10 3 ζ h.q.hc h.q.hL h.q.hi h.pay.pos ut uv uk ez kz kwz z0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpcde5efc658k10 4 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos ut uv uk ez kz kwz d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 5 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg ie d0x0 d1x1
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 0 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 6 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 8 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 9 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ie z0x0 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lpcde5efc658k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 10 ζ h.q.hi h.b0 h.cz h.pay.pos um ut uv cm ie ef gr her z0x0 d0x1 d1x2
    ·exact False.elim (FQ.f3 lpcde5efc658k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lpcde5efc658k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 5 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 6 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 7 ζ h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pole.1 h.pay.floor uv av cm ie gr her hw z0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcde5efc658k22 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs hL d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lpcde5efc658k1 0 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcde5efc658k22 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpcde5efc658k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcde5efc658k22 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hs wax1 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lpcde5efc658k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f17 lpcde5efc658k22 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk ur hs rv lmu g0x0 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs rv g0x0 wax0 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcde5efc658k22 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs hL lmu2 g0x0 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 11 ζ h.q.hi h.cz h.pay.pos ut uv ur cm ie hk hs rv lmu2 g0x0 y2 d0x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lpcde5efc658k6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lpcde5efc658k6 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 12 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 r (230) with d1x0|d1x0
     ·rcases splitGap53 h.q.hp (by decide) (114) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lpcde5efc658k7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact False.elim (FQ.f9 lpcde5efc658k7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (115) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 d0x1 d2x0 d3x0 d4x0
       ·rcases step53 k (141) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 d0x1 d3x1 d3x2 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos um hg high.eq wax0 d0x1 d2x0 d3x1 d3x2 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact False.elim (FQ.f6 lpcde5efc658k4 0 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k17 15 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 d0x1 d2x0 d2x1 d2x5 d3x0
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (89) with d1x0|d1x0
     ·rcases step53 k (165) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lpcde5efc658k6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 1 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 d0x2 d1x0 d2x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lpcde5efc658k1 3 d2x0 d3x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lpcde5efc658k16 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ie g0x0 wax0 d0x2 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 d0x2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 d0x2 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg ie high.eq wax0 d0x2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 d0x2 d2x1 d2x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (87) with d4x0|d4x0
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpcde5efc658k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (86) with d8x0|d8x0
            ·rcases step53 p (322) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 6 ζ h.q.hc h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d9x0
             ·rcases step53 k (213) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 7 ζ h.q.hc h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 8 ζ h.q.hc h.q.hi h.q.ha h.cz g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 a (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 9 ζ h.q.hc h.q.hi h.cz high.eq g0x0 wax1 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 10 ζ h.q.hc h.cz lm high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
           ·exact False.elim (FQ.f6 lpcde5efc658k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d6x4)
        ·rcases step53 r (170) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lpcde5efc658k4 1 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (286) with d8x0|d8x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact False.elim (FQ.f8 lpcde5efc658k6 6 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d8x0 d9x0)
             ·rcases step53 T (355) with d10x0|d10x0
              ·rcases step53 p (271) with d11x0|d11x0
               ·exact False.elim (FQ.f11 lpcde5efc658k9 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d10x0 d11x0)
               ·rcases step53 k (212) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lpcde5efc658k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact False.elim (FQ.f10 lpcde5efc658k8 0 h.q.he.2 un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0 d12x0)
              ·rcases step53 k (212) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lpcde5efc658k6 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 11 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d5x0 d6x0 d7x0 d9x0 d11x0
            ·rcases step53 i (0) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 12 ζ h.q.hc h.cz h.pay.floor lm high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 13 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lpcde5efc658k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f2 lpcde5efc658k1 4 un d4x0 d6x4)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (304) with d6x0|d6x0
          ·rcases step53 T (340) with d7x0|d7x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact False.elim (FQ.f11 lpcde5efc658k9 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 14 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0
           ·rcases step53 k (213) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k18 15 ζ h.q.hc h.q.hv.1 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 0 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (213) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 1 ζ h.q.hc h.q.hv.1 h.cz ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lpcde5efc658k22 5 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d8x0
            ·rcases step53 T (347) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 2 ζ h.q.hc h.q.he.1 h.q.hi h.cz high.eq g0x0 wax0 wax1 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 3 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor high.eq g0x0 wax0 wax1 d2x2 d3x0 d4x0 d5x0 d7x0 d9x0
         ·rcases step53 k (213) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lpcde5efc658k7 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d6x0 d7x0)
           ·rcases step53 r (172) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lpcde5efc658k5 0 h.q.hv.1 ya hg ie lm d3x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 4 ζ h.q.hc h.q.hv.1 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 d1x1 d2x2 d6x0 d8x0
          ·rcases step53 r (172) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lpcde5efc658k3 0 hg high.eq wax0 d5x2 d6x0 d7x0)
           ·rcases splitGap53 h.q.hp (by decide) (86) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 5 ζ h.q.hc h.q.hi h.cz h.pay.floor um high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 6 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.floor um high.eq g0x0 wax0 wax1 d1x1 d2x2 d4x0 d6x0 d8x0
        ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
      ·rcases step53 r (170) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lpcde5efc658k5 1 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (798) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lpcde5efc658k7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d5x0)
         ·rcases step53 k (213) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 7 ζ h.q.hc h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 8 ζ h.q.hc h.q.hi h.q.ha h.cz ut g0x0 wax1 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f7 lpcde5efc658k5 2 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
        ·exact False.elim (FQ.f1 lpcde5efc658k0 1 d0x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 9 ζ h.q.hc h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
         ·exact False.elim (FQ.f2 lpcde5efc658k1 5 ay d4x1 d5x0)
         ·rcases step53 p (829) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 10 ζ h.q.hc h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x3 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 11 ζ h.q.hc h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d3x0 d4x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 12 ζ h.q.hc h.q.hi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x2 d2x0 d3x0 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 13 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lpcde5efc658k6 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 14 ζ h.q.hc h.q.hi h.q.ha h.cz ut hg high.eq wax0 wax1 d0x0 d0x2 d0x3 d1x0 d2x2 d3x0
     ·exact False.elim (FQ.f6 lpcde5efc658k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 15 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k19 15 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (85) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (215) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz av lm high.eq high.w2 g0x0 wax0 d1x1 d2x1 d3x0 d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 1 ζ h.q.hc h.q.hL h.q.ha h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 d2x1 d3x0 d4x0
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor lm high.eq g0x0 wax0 d1x1 d2x1 d3x0 d4x0 d5x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 3 ζ h.q.hc h.q.hL h.q.hv.1 h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 d1x1 d2x1 d3x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor um high.eq g0x0 eq7 d1x1 d2x1 d4x0 d5x2 d6x0
         ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d4x4)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz ut ie high.eq high.w2 g0x0 wax0 d0x0 d0x3 d1x1 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 6 ζ h.q.hc h.q.hL h.q.hi h.cz ut ie high.eq g0x0 wax0 d0x0 d0x1 d0x2 d0x3 d1x1 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 7 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.cz ut lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lpcde5efc658k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 11 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.cz ut lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact False.elim (FQ.f6 lpcde5efc658k4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 13 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 14 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie high.eq g0x0 g0x1 y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lpcde5efc658k0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k20 15 ζ h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.cz ut high.eq high.w2 g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 1 ζ h.q.hL h.q.hi h.cz ut uv ie high.eq high.w2 high.w5 g0x0 g0x1 y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 2 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 2 ζ h.q.hL h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 g0x1 y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 3 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie high.eq g0x0 g0x1 y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm high.eq high.w2 g0x0 g0x1 y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 5 ζ h.q.hL h.q.he.1 h.q.hi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lpcde5efc658k21 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq high.w2 g0x0 g0x1 y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x217tr1

section ProofsLocalPay72PriceProofG25663x162
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp17ccd15df5r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp17ccd15df5r1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp17ccd15df5r2:FQ.R:=.le (.mul (2) (.k 1024)) (.v 0)
private noncomputable def lp17ccd15df5r3:FQ.R:=.eq (.v 0) (.k 1024)
private noncomputable def lp17ccd15df5r4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp17ccd15df5r5:FQ.R:=.le (.v 1) (.k 2049)
private noncomputable def lp17ccd15df5r6:FQ.R:=.le (.mul (4) (.add (.k 512) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp17ccd15df5r7:FQ.R:=.le (.k 1024) (.v 0)
private noncomputable def lp17ccd15df5r8:FQ.R:=.le (.mul (4) (.v 0)) (.v 1)
private noncomputable def lp17ccd15df5r9:FQ.R:=.le (.v 1) (.k 1024)
private noncomputable def lp17ccd15df5r10:FQ.R:=.le (.v 1) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r11:FQ.R:=.le (.v 1) (.mul (3) (.k 1024))
private noncomputable def lp17ccd15df5r12:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp17ccd15df5r13:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp17ccd15df5r14:FQ.R:=.le (.mul (4) (.add (.k 855) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp17ccd15df5r15:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp17ccd15df5r16:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp17ccd15df5r17:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp17ccd15df5r18:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 1024)
private noncomputable def lp17ccd15df5r19:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r20:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp17ccd15df5r21:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp17ccd15df5r22:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp17ccd15df5r23:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp17ccd15df5r24:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp17ccd15df5r25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp17ccd15df5r26:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp17ccd15df5r27:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r28:FQ.R:=.le (.k 3) (.v 2)
private noncomputable def lp17ccd15df5r29:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 4)
private noncomputable def lp17ccd15df5r30:FQ.R:=.le (.v 3) (.k 684)
private noncomputable def lp17ccd15df5r31:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp17ccd15df5r32:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp17ccd15df5r33:FQ.R:=.le (.neg (.v 2)) (.v 3)
private noncomputable def lp17ccd15df5r34:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 1023))
private noncomputable def lp17ccd15df5r35:FQ.R:=.le (.add (.neg (.k 10246)) (.k 1)) (.v 5)
private noncomputable def lp17ccd15df5r36:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul (1024) (.neg (.k 49)))
private noncomputable def lp17ccd15df5r37:FQ.R:=.le (.add (.neg (.k 10248)) (.k 1)) (.v 5)
private noncomputable def lp17ccd15df5r38:FQ.R:=.le (.add (.neg (.k 10247)) (.k 1)) (.v 5)
private noncomputable def lp17ccd15df5r39:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp17ccd15df5r40:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp17ccd15df5r41:FQ.R:=.le (.k 1024) (.v 3)
private noncomputable def lp17ccd15df5r42:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 4)
private noncomputable def lp17ccd15df5r43:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 4))
private noncomputable def lp17ccd15df5r44:FQ.R:=.le (.v 5) (.k 682)
private noncomputable def lp17ccd15df5r45:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 5) (.v 2))) (.v 0))
private noncomputable def lp17ccd15df5r46:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r47:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp17ccd15df5r48:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp17ccd15df5r49:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp17ccd15df5r50:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp17ccd15df5r51:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp17ccd15df5r52:FQ.R:=.le (.neg (.v 1)) (.v 3)
private noncomputable def lp17ccd15df5r53:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 4))) (.k 34)) (.mul (31) (.v 1))) (.v 2)) (.v 5)) (.v 6)
private noncomputable def lp17ccd15df5r54:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp17ccd15df5r55:FQ.R:=.le (.v 6) (.k 40909)
private noncomputable def lp17ccd15df5r56:FQ.R:=.le (.v 4) (.neg (.k 10246))
private noncomputable def lp17ccd15df5r57:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 1)))) (.add (.mul (3) (.sub (.v 2) (.v 3))) (.v 4))
private noncomputable def lp17ccd15df5r58:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 0))
private noncomputable def lp17ccd15df5r59:FQ.R:=.eq (.v 1) (.k 1024)
private noncomputable def lp17ccd15df5r60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 0)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r61:FQ.R:=.le (.sub (.v 0) (.v 4)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r62:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 0)
private noncomputable def lp17ccd15df5r63:FQ.R:=.le (.v 6) (.k 853)
private noncomputable def lp17ccd15df5r64:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp17ccd15df5r65:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lp17ccd15df5r66:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 5))
private noncomputable def lp17ccd15df5r67:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp17ccd15df5r68:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp17ccd15df5r69:FQ.R:=.le (.v 6) (.k 684)
private noncomputable def lp17ccd15df5r70:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 1))) (.v 5))
private noncomputable def lp17ccd15df5r71:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 4))
private noncomputable def lp17ccd15df5r72:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.v 5)) (.v 2))
private noncomputable def lp17ccd15df5r73:FQ.R:=.le (.v 4) (.k 682)
private noncomputable def lp17ccd15df5r74:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp17ccd15df5r75:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 5)) (.v 6))
private noncomputable def lp17ccd15df5r76:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.mul (4) (.v 2)))
private noncomputable def lp17ccd15df5r77:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r78:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp17ccd15df5r79:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp17ccd15df5r80:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp17ccd15df5r81:FQ.R:=.le (.sub (.mul (2) (.v 5)) (.mul (2) (.v 2))) (.v 6)
private noncomputable def lp17ccd15df5r82:FQ.R:=.le (.v 5) (.add (.v 7) (.v 2))
private noncomputable def lp17ccd15df5r83:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.k 1024)
private noncomputable def lp17ccd15df5r84:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 4)) (.mul (4) (.v 5))) (.v 6)) (.v 0)) (.sub (.add (.k 34) (.mul (31) (.v 2))) (.k 1))
private noncomputable def lp17ccd15df5r85:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r86:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5)))
private noncomputable def lp17ccd15df5r87:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp17ccd15df5r88:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def lp17ccd15df5r89:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp17ccd15df5r90:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp17ccd15df5r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 1024))
private noncomputable def lp17ccd15df5r92:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 1024))
private noncomputable def lp17ccd15df5r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (5) (.k 1024))
private noncomputable def lp17ccd15df5r94:FQ.R:=.le (.v 7) (.k 716)
private noncomputable def lp17ccd15df5r95:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 0)) (.mul (4) (.v 1))) (.k 34)) (.mul (31) (.v 2))) (.v 3)) (.v 4)) (.v 5)
private noncomputable def lp17ccd15df5r96:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 7))
private noncomputable def lp17ccd15df5r97:FQ.R:=.le (.mul (5) (.v 1)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp17ccd15df5r98:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def lp17ccd15df5r99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 7)) (.v 1))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r100:FQ.R:=.le (.sub (.v 7) (.v 4)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r101:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 7)
private noncomputable def lp17ccd15df5r102:FQ.R:=.le (.v 5) (.k 1310)
private noncomputable def lp17ccd15df5r103:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp17ccd15df5r104:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp17ccd15df5r105:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp17ccd15df5r106:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp17ccd15df5r107:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def lp17ccd15df5r108:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 3)) (.v 6))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r109:FQ.R:=.le (.v 7) (.k 852)
private noncomputable def lp17ccd15df5r110:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 1)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 0))
private noncomputable def lp17ccd15df5r111:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 1))
private noncomputable def lp17ccd15df5r112:FQ.R:=.eq (.v 2) (.k 1024)
private noncomputable def lp17ccd15df5r113:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 5))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r114:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 4)))
private noncomputable def lp17ccd15df5r115:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp17ccd15df5r116:FQ.R:=.le (.v 4) (.add (.v 3) (.v 2))
private noncomputable def lp17ccd15df5r117:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 5))) (.k 34)) (.mul (31) (.v 2)))) (.mul (40) (.v 6))) (.k 66)) (.mul (3) (.add (.add (.v 7) (.mul (8) (.v 8))) (.mul (4) (.v 4))))
private noncomputable def lp17ccd15df5r118:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp17ccd15df5r119:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 1023))
private noncomputable def lp17ccd15df5r120:FQ.R:=.le (.v 5) (.neg (.k 10246))
private noncomputable def lp17ccd15df5r121:FQ.R:=.le (.v 7) (.k 40913)
private noncomputable def lp17ccd15df5r122:FQ.R:=.le (.v 5) (.neg (.k 10247))
private noncomputable def lp17ccd15df5r123:FQ.R:=.le (.v 7) (.k 40920)
private noncomputable def lp17ccd15df5r124:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lp17ccd15df5r125:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lp17ccd15df5r126:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 5)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 1) (.v 3))) (.v 4))
private noncomputable def lp17ccd15df5r127:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 5))
private noncomputable def lp17ccd15df5r128:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 5)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r129:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 5) (.v 4))
private noncomputable def lp17ccd15df5r130:FQ.R:=.le (.v 8) (.k 853)
private noncomputable def lp17ccd15df5r131:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lp17ccd15df5r132:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp17ccd15df5r133:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r134:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp17ccd15df5r135:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp17ccd15df5r136:FQ.R:=.le (.v 8) (.k 3358)
private noncomputable def lp17ccd15df5r137:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (4) (.v 8))) (.mul (10) (.v 2))) (.mul (48) (.v 1))) (.k 28)) (.v 9)
private noncomputable def lp17ccd15df5r138:FQ.R:=.le (.sub (.v 8) (.mul (2) (.v 2))) (.mul (4) (.k 342))
private noncomputable def lp17ccd15df5r139:FQ.R:=.le (.v 9) (.k 1346)
private noncomputable def lp17ccd15df5r140:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 7)
private noncomputable def lp17ccd15df5r141:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 5))
private noncomputable def lp17ccd15df5r142:FQ.R:=.eq (.v 3) (.k 1024)
private noncomputable def lp17ccd15df5r143:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 5)) (.v 2))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r144:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 6)) (.mul (4) (.v 2))) (.v 4)) (.v 0))) (.mul (4) (.v 7))) (.mul (10) (.v 1))) (.mul (48) (.v 8))) (.k 28)) (.v 9)
private noncomputable def lp17ccd15df5r145:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r146:FQ.R:=.le (.v 9) (.k 1310)
private noncomputable def lp17ccd15df5r147:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def lp17ccd15df5r148:FQ.R:=.le (.v 7) (.k 1379)
private noncomputable def lp17ccd15df5r149:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 6)
private noncomputable def lp17ccd15df5r150:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 3)
private noncomputable def lp17ccd15df5r151:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 6) (.v 2))) (.v 3))
private noncomputable def lp17ccd15df5r152:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 4))
private noncomputable def lp17ccd15df5r153:FQ.R:=.eq (.v 5) (.k 1024)
private noncomputable def lp17ccd15df5r154:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r155:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 7))) (.v 6)) (.v 3))) (.mul (4) (.v 9))) (.mul (10) (.v 1))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp17ccd15df5r156:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r157:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def lp17ccd15df5r158:FQ.R:=.le (.v 9) (.k 1379)
private noncomputable def lp17ccd15df5r159:FQ.R:=.le (.v 10) (.k 1295)
private noncomputable def lp17ccd15df5r160:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp17ccd15df5r161:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 7)) (.v 4))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r162:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 8)) (.mul (4) (.v 4))) (.v 6)) (.v 0))) (.mul (4) (.v 9))) (.mul (10) (.v 3))) (.mul (48) (.v 2))) (.k 28)) (.v 10)
private noncomputable def lp17ccd15df5r163:FQ.R:=.le (.sub (.v 7) (.v 0)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r164:FQ.R:=.le (.v 10) (.k 1310)
private noncomputable def lp17ccd15df5r165:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 8)
private noncomputable def lp17ccd15df5r166:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 5)) (.mul (4) (.v 4))) (.mul (2) (.v 3))) (.mul (5) (.v 2))) (.k 2))
private noncomputable def lp17ccd15df5r167:FQ.R:=.le (.v 10) (.k 1328)
private noncomputable def lp17ccd15df5r168:FQ.R:=.le (.v 9) (.k 1364)
private noncomputable def lp17ccd15df5r169:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27946993183) (.sub (.v 0) (.v 1))) (.mul (26847897382) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5015298822) (.v 3))) (.mul (19460820723) (.sub (.v 4) (.v 5)))) (.mul (-24476103545) (.v 6))) (.mul (-4227591501) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (545261953) (.v 9))) (.mul (813912350) (.v 10))) (.mul (100) (.v 11))) (.mul (1008593595) (.v 12))) (.mul (458371876) (.v 13))) (.mul (371717383) (.v 14))) (.k 0)
private noncomputable def lp17ccd15df5r170:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp17ccd15df5r171:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp17ccd15df5r172:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp17ccd15df5r173:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp17ccd15df5r174:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp17ccd15df5r175:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp17ccd15df5r176:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp17ccd15df5r177:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp17ccd15df5r178:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp17ccd15df5r179:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp17ccd15df5r180:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp17ccd15df5r181:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp17ccd15df5r182:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp17ccd15df5r183:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp17ccd15df5r184:FQ.R:=.le (.k 1024) (.v 11)
private noncomputable def lp17ccd15df5r185:FQ.R:=.le (.mul (0) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r186:FQ.R:=.le (.neg (.k 1024)) (.v 12)
private noncomputable def lp17ccd15df5r187:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp17ccd15df5r188:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp17ccd15df5r189:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp17ccd15df5r190:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp17ccd15df5r191:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp17ccd15df5r192:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp17ccd15df5r193:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 1024))
private noncomputable def lp17ccd15df5r194:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp17ccd15df5r195:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r196:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 1024))
private noncomputable def lp17ccd15df5r197:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp17ccd15df5r198:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp17ccd15df5r199:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp17ccd15df5r200:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp17ccd15df5r201:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 1024)
private noncomputable def lp17ccd15df5r202:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r203:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp17ccd15df5r204:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r205:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 512))
private noncomputable def lp17ccd15df5r206:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp17ccd15df5r207:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp17ccd15df5r208:FQ.R:=.le (.add (.k 2049) (.k 1)) (.v 10)
private noncomputable def lp17ccd15df5r209:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp17ccd15df5r210:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp17ccd15df5r211:FQ.R:=.le (.mul (4) (.add (.k 512) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp17ccd15df5r212:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp17ccd15df5r213:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 514))
private noncomputable def lp17ccd15df5r214:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp17ccd15df5r215:FQ.R:=.le (.v 9) (.k 1976)
private noncomputable def lp17ccd15df5r216:FQ.R:=.le (.add (.k 1976) (.k 1)) (.v 9)
private noncomputable def lp17ccd15df5r217:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp17ccd15df5r218:FQ.R:=.le (.mul (4) (.add (.k 514) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp17ccd15df5r219:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp17ccd15df5r220:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp17ccd15df5r221:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp17ccd15df5r222:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp17ccd15df5r223:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp17ccd15df5r224:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp17ccd15df5r225:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp17ccd15df5r226:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r227:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp17ccd15df5r228:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp17ccd15df5r229:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp17ccd15df5r230:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp17ccd15df5r231:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp17ccd15df5r232:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp17ccd15df5r233:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp17ccd15df5r234:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp17ccd15df5r235:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp17ccd15df5r236:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp17ccd15df5r237:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r238:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp17ccd15df5r239:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp17ccd15df5r240:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp17ccd15df5r241:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp17ccd15df5r242:FQ.R:=.le (.v 15) (.mul (2) (.v 4))
private noncomputable def lp17ccd15df5r243:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r244:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r245:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r246:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r247:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r248:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r249:FQ.R:=.le (.mul (3) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp17ccd15df5r250:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r251:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (27946993183) (.sub (.v 0) (.v 1))) (.mul (26847897382) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (5015298822) (.v 3))) (.mul (19460820723) (.sub (.v 4) (.v 5)))) (.mul (-24476103545) (.v 6))) (.mul (-4227591501) (.sub (.v 7) (.v 5)))) (.mul (30000000000) (.v 8))) (.mul (30000005000) (.v 6))) (.mul (545261953) (.v 9))) (.mul (813912350) (.v 10))) (.mul (-10390019563) (.v 11))) (.mul (100) (.v 12))) (.mul (1008593595) (.v 13))) (.mul (458371876) (.v 14))) (.mul (371717383) (.v 15))) (.k 0)
private noncomputable def lp17ccd15df5r252:FQ.R:=.le (.neg (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r253:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp17ccd15df5r254:FQ.R:=.le (.sub (.v 11) (.k 1024)) (.v 8)
private noncomputable def lp17ccd15df5r255:FQ.R:=.le (.add (.sub (.mul (5) (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0)))) (.mul (40) (.v 4))) (.k 66)) (.mul (3) (.add (.add (.v 9) (.mul (8) (.v 10))) (.mul (4) (.v 5))))
private noncomputable def lp17ccd15df5r256:FQ.R:=.le (.add (.mul (-12) (.k 1024)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp17ccd15df5r257:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp17ccd15df5r258:FQ.R:=.le (.add (.mul (-6) (.k 1024)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def lp17ccd15df5r259:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 1023))
private noncomputable def lp17ccd15df5r260:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (1024) (.neg (.k 49)))
private noncomputable def lp17ccd15df5r261:FQ.R:=.le (.v 7) (.neg (.k 10248))
private noncomputable def lp17ccd15df5r262:FQ.R:=.le (.mul (1024) (.add (.neg (.k 49)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp17ccd15df5r263:FQ.R:=.le (.v 7) (.neg (.k 10247))
private noncomputable def lp17ccd15df5r264:FQ.R:=.le (.v 7) (.neg (.k 10246))
private noncomputable def lp17ccd15df5r265:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp17ccd15df5r266:FQ.R:=.le (.add (.k 40909) (.k 1)) (.v 9)
private noncomputable def lp17ccd15df5r267:FQ.R:=.le (.mul (2) (.add (.k 1023) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp17ccd15df5r268:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp17ccd15df5r269:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp17ccd15df5r270:FQ.R:=.le (.mul (-12) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r271:FQ.R:=.le (.mul (-6) (.k 1024)) (.v 15)
private noncomputable def lp17ccd15df5r272:FQ.R:=.le (.mul (2) (.k 1024)) (.v 11)
private noncomputable def lp17ccd15df5r273:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp17ccd15df5r274:FQ.R:=.eq (.v 11) (.mul (3) (.k 1024))
private noncomputable def lp17ccd15df5r275:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp17ccd15df5r276:FQ.R:=.le (.mul (4) (.k 1024)) (.v 11)
private noncomputable def lp17ccd15df5r277:FQ.R:=.le (.mul (4) (.k 1024)) (.v 8)
private noncomputable def lp17ccd15df5r278:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp17ccd15df5r279:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp17ccd15df5r280:FQ.R:=.le (.mul (2) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp17ccd15df5r281:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 1024))) (.v 14)
private noncomputable def lp17ccd15df5r282:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp17ccd15df5r283:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp17ccd15df5r284:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp17ccd15df5r285:FQ.R:=.eq (.v 11) (.k 1024)
private noncomputable def lp17ccd15df5r286:FQ.R:=.le (.mul (4) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r287:FQ.R:=.le (.mul (9) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r288:FQ.R:=.le (.mul (6) (.k 1024)) (.v 15)
private noncomputable def lp17ccd15df5r289:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp17ccd15df5r290:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp17ccd15df5r291:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp17ccd15df5r292:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp17ccd15df5r293:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp17ccd15df5r294:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp17ccd15df5r295:FQ.R:=.le (.add (.k 1024) (.v 6)) (.v 4)
private noncomputable def lp17ccd15df5r296:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp17ccd15df5r297:FQ.R:=.le (.mul (5) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp17ccd15df5r298:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r299:FQ.R:=.le (.mul (7) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp17ccd15df5r300:FQ.R:=.le (.mul (-5) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r301:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp17ccd15df5r302:FQ.R:=.le (.v 16) (.k 1024)
private noncomputable def lp17ccd15df5r303:FQ.R:=.le (.mul (-4) (.k 1024)) (.v 15)
private noncomputable def lp17ccd15df5r304:FQ.R:=.le (.mul (2) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r305:FQ.R:=.le (.mul (2) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r306:FQ.R:=.le (.v 16) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r307:FQ.R:=.le (.mul (0) (.k 1024)) (.v 15)
private noncomputable def lp17ccd15df5r308:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp17ccd15df5r309:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp17ccd15df5r310:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp17ccd15df5r311:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp17ccd15df5r312:FQ.R:=.le (.mul (-9) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r313:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 1024))
private noncomputable def lp17ccd15df5r314:FQ.R:=.le (.v 7) (.k 1126)
private noncomputable def lp17ccd15df5r315:FQ.R:=.le (.add (.k 1126) (.k 1)) (.v 7)
private noncomputable def lp17ccd15df5r316:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp17ccd15df5r317:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp17ccd15df5r318:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 1024))
private noncomputable def lp17ccd15df5r319:FQ.R:=.le (.mul (-2) (.k 1024)) (.v 15)
private noncomputable def lp17ccd15df5r320:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 1024))
private noncomputable def lp17ccd15df5r321:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 358))
private noncomputable def lp17ccd15df5r322:FQ.R:=.le (.add (.k 716) (.k 1)) (.v 4)
private noncomputable def lp17ccd15df5r323:FQ.R:=.le (.mul (2) (.add (.k 358) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp17ccd15df5r324:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp17ccd15df5r325:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 1024))
private noncomputable def lp17ccd15df5r326:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp17ccd15df5r327:FQ.R:=.le (.mul (-3) (.k 1024)) (.v 15)
private noncomputable def lp17ccd15df5r328:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 341))
private noncomputable def lp17ccd15df5r329:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 342))
private noncomputable def lp17ccd15df5r330:FQ.R:=.le (.v 3) (.k 853)
private noncomputable def lp17ccd15df5r331:FQ.R:=.le (.add (.k 1346) (.k 1)) (.v 9)
private noncomputable def lp17ccd15df5r332:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def lp17ccd15df5r333:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 343))
private noncomputable def lp17ccd15df5r334:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp17ccd15df5r335:FQ.R:=.le (.add (.k 852) (.k 1)) (.v 3)
private noncomputable def lp17ccd15df5r336:FQ.R:=.le (.mul (4) (.add (.k 343) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp17ccd15df5r337:FQ.R:=.le (.add (.k 1310) (.k 1)) (.v 9)
private noncomputable def lp17ccd15df5r338:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp17ccd15df5r339:FQ.R:=.le (.mul (2) (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp17ccd15df5r340:FQ.R:=.le (.v 9) (.k 1328)
private noncomputable def lp17ccd15df5r341:FQ.R:=.le (.add (.k 1328) (.k 1)) (.v 9)
private noncomputable def lp17ccd15df5r342:FQ.R:=.le (.add (.k 684) (.k 1)) (.v 4)
private noncomputable def lp17ccd15df5r343:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def lp17ccd15df5r344:FQ.R:=.le (.add (.k 3358) (.k 1)) (.v 9)
private noncomputable def lp17ccd15df5r345:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r346:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp17ccd15df5r347:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp17ccd15df5r348:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp17ccd15df5r349:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp17ccd15df5r350:FQ.R:=.le (.mul (-8) (.k 1024)) (.v 14)
private noncomputable def lp17ccd15df5r351:FQ.R:=.le (.v 3) (.k 1109)
private noncomputable def lp17ccd15df5r352:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (7) (.k 1024))
private noncomputable def lp17ccd15df5r353:FQ.R:=.le (.add (.k 1109) (.k 1)) (.v 3)
private noncomputable def lp17ccd15df5r354:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp17ccd15df5r355:FQ.R:=.le (.mul (8) (.k 1024)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp17ccd15df5r356:FQ.R:=.eq (.v 11) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r357:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp17ccd15df5r358:FQ.R:=.le (.v 17) (.k 1024)
private noncomputable def lp17ccd15df5r359:FQ.R:=.le (.v 17) (.mul (2) (.k 1024))
private noncomputable def lp17ccd15df5r360:FQ.R:=.le (.v 17) (.mul (3) (.k 1024))
private noncomputable def lp17ccd15df5r361:FQ.R:=.le (.sub (.v 17) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r362:FQ.R:=.le (.sub (.v 16) (.k 1024)) (.v 13)
private noncomputable def lp17ccd15df5r363:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 16))) (.v 15)
private noncomputable def lp17ccd15df5r364:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 17))) (.v 14)
private noncomputable def lp17ccd15df5r365:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp17ccd15df5r366:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp17ccd15df5r367:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp17ccd15df5r368:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 17))) (.v 15)
private noncomputable def lp17ccd15df5r369:FQ.R:=.le (.add (.mul (-3) (.k 1024)) (.mul (3) (.v 18))) (.v 14)
private noncomputable def lp17ccd15df5r370:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp17ccd15df5r371:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp17ccd15df5r372:FQ.R:=.le (.add (.mul (-2) (.k 1024)) (.mul (2) (.v 18))) (.v 15)
private noncomputable def lp17ccd15df5r373:FQ.R:=.le (.v 18) (.sub (.mul (4) (.v 11)) (.k 1024))
private noncomputable def lp17ccd15df5r374:FQ.R:=.le (.mul (4) (.v 11)) (.v 18)
@[reducible] private noncomputable def lp17ccd15df5c0:List FQ.C:=[⟨[lp17ccd15df5r0,lp17ccd15df5r1],[1,1]⟩,⟨[lp17ccd15df5r1,lp17ccd15df5r0],[1,1]⟩,⟨[lp17ccd15df5r2,lp17ccd15df5r3],[1,1]⟩]
private theorem lp17ccd15df5k0:FQ.allOk 1 lp17ccd15df5c0=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c1:List FQ.C:=[⟨[lp17ccd15df5r4,lp17ccd15df5r5,lp17ccd15df5r6],[2,1,1]⟩,⟨[lp17ccd15df5r7,lp17ccd15df5r8,lp17ccd15df5r9],[4,1,1]⟩,⟨[lp17ccd15df5r7,lp17ccd15df5r8,lp17ccd15df5r10],[4,1,1]⟩,⟨[lp17ccd15df5r7,lp17ccd15df5r8,lp17ccd15df5r11],[4,1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r12,lp17ccd15df5r13],[2,1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r14,lp17ccd15df5r13],[2,1,1]⟩]
private theorem lp17ccd15df5k1:FQ.allOk 2 lp17ccd15df5c1=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c2:List FQ.C:=[⟨[lp17ccd15df5r15,lp17ccd15df5r16],[1,1]⟩,⟨[lp17ccd15df5r17,lp17ccd15df5r18],[1,1]⟩,⟨[lp17ccd15df5r19,lp17ccd15df5r20],[1,1]⟩,⟨[lp17ccd15df5r20,lp17ccd15df5r19],[1,1]⟩]
private theorem lp17ccd15df5k2:FQ.allOk 3 lp17ccd15df5c2=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c3:List FQ.C:=[⟨[lp17ccd15df5r21,lp17ccd15df5r22,lp17ccd15df5r23,lp17ccd15df5r24,lp17ccd15df5r25],[3,2,1,1,2]⟩]
private theorem lp17ccd15df5k3:FQ.allOk 4 lp17ccd15df5c3=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c4:List FQ.C:=[⟨[lp17ccd15df5r7,lp17ccd15df5r26,lp17ccd15df5r27,lp17ccd15df5r28,lp17ccd15df5r29,lp17ccd15df5r30],[8,-4,1,4,4,8]⟩]
private theorem lp17ccd15df5k4:FQ.allOk 5 lp17ccd15df5c4=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c5:List FQ.C:=[⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r33,lp17ccd15df5r34,lp17ccd15df5r35,lp17ccd15df5r36],[4,4,4,4,4,4,1]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r33,lp17ccd15df5r34,lp17ccd15df5r37,lp17ccd15df5r36],[4,4,4,4,4,4,1]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r33,lp17ccd15df5r34,lp17ccd15df5r38,lp17ccd15df5r36],[4,4,4,4,4,4,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r40,lp17ccd15df5r41,lp17ccd15df5r42,lp17ccd15df5r43,lp17ccd15df5r44],[3,2,3,4,1,1,6]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r41,lp17ccd15df5r45,lp17ccd15df5r46,lp17ccd15df5r47],[5,3,3,4,1,6,3]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r48,lp17ccd15df5r49,lp17ccd15df5r50,lp17ccd15df5r51],[2,1,1,1,-3,1]⟩]
private theorem lp17ccd15df5k5:FQ.allOk 6 lp17ccd15df5c5=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c6:List FQ.C:=[⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r40,lp17ccd15df5r52,lp17ccd15df5r53,lp17ccd15df5r54,lp17ccd15df5r55,lp17ccd15df5r56],[39,38,1,8,1,1,1,4]⟩,⟨[lp17ccd15df5r57,lp17ccd15df5r58,lp17ccd15df5r59,lp17ccd15df5r60,lp17ccd15df5r61,lp17ccd15df5r62,lp17ccd15df5r63,lp17ccd15df5r24],[4,12,8,-3,4,4,12,12]⟩,⟨[lp17ccd15df5r57,lp17ccd15df5r58,lp17ccd15df5r59,lp17ccd15df5r60,lp17ccd15df5r61,lp17ccd15df5r62,lp17ccd15df5r24,lp17ccd15df5r63],[4,12,8,-3,4,4,12,12]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r64,lp17ccd15df5r41,lp17ccd15df5r65,lp17ccd15df5r66,lp17ccd15df5r67,lp17ccd15df5r68,lp17ccd15df5r69],[3,3,4,3,1,2,3,8]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r40,lp17ccd15df5r41,lp17ccd15df5r70,lp17ccd15df5r71,lp17ccd15df5r72,lp17ccd15df5r73],[3,3,5,6,1,-1,1,9]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r74,lp17ccd15df5r41,lp17ccd15df5r75,lp17ccd15df5r76,lp17ccd15df5r77,lp17ccd15df5r78,lp17ccd15df5r51],[3,1,2,-1,1,3,-5,-1]⟩]
private theorem lp17ccd15df5k6:FQ.allOk 7 lp17ccd15df5c6=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c7:List FQ.C:=[⟨[lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r79,lp17ccd15df5r80,lp17ccd15df5r81,lp17ccd15df5r82,lp17ccd15df5r83,lp17ccd15df5r84],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r79,lp17ccd15df5r80,lp17ccd15df5r81,lp17ccd15df5r82,lp17ccd15df5r85,lp17ccd15df5r84],[1,51,43,2,2,1,4,-1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r79,lp17ccd15df5r80,lp17ccd15df5r81,lp17ccd15df5r82,lp17ccd15df5r86,lp17ccd15df5r84],[1,51,43,2,2,1,4,1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r40,lp17ccd15df5r79,lp17ccd15df5r87,lp17ccd15df5r88,lp17ccd15df5r89,lp17ccd15df5r90,lp17ccd15df5r91],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r40,lp17ccd15df5r79,lp17ccd15df5r87,lp17ccd15df5r88,lp17ccd15df5r89,lp17ccd15df5r90,lp17ccd15df5r92],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r40,lp17ccd15df5r79,lp17ccd15df5r87,lp17ccd15df5r88,lp17ccd15df5r90,lp17ccd15df5r93,lp17ccd15df5r94],[14,6,6,2,2,12,-6,1,10]⟩,⟨[lp17ccd15df5r95,lp17ccd15df5r96,lp17ccd15df5r97,lp17ccd15df5r98,lp17ccd15df5r99,lp17ccd15df5r100,lp17ccd15df5r101,lp17ccd15df5r102,lp17ccd15df5r103],[5,5,11,54,-10,27,28,5,210]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r39,lp17ccd15df5r104,lp17ccd15df5r105,lp17ccd15df5r106,lp17ccd15df5r107,lp17ccd15df5r108,lp17ccd15df5r109],[12,8,4,4,12,8,-3,12]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r110,lp17ccd15df5r111,lp17ccd15df5r112,lp17ccd15df5r113,lp17ccd15df5r114,lp17ccd15df5r115,lp17ccd15df5r63],[14,4,12,8,-3,6,6,12]⟩]
private theorem lp17ccd15df5k7:FQ.allOk 8 lp17ccd15df5c7=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c8:List FQ.C:=[⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r33,lp17ccd15df5r116,lp17ccd15df5r117,lp17ccd15df5r118,lp17ccd15df5r119,lp17ccd15df5r120,lp17ccd15df5r121],[40,195,195,28,12,1,24,40,20,3]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r33,lp17ccd15df5r116,lp17ccd15df5r117,lp17ccd15df5r118,lp17ccd15df5r119,lp17ccd15df5r122,lp17ccd15df5r123],[40,195,195,28,12,1,24,40,20,3]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r124,lp17ccd15df5r125,lp17ccd15df5r126,lp17ccd15df5r127,lp17ccd15df5r98,lp17ccd15df5r128,lp17ccd15df5r129,lp17ccd15df5r130,lp17ccd15df5r131],[3,1,3,1,4,4,-1,2,4,1]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r32,lp17ccd15df5r132,lp17ccd15df5r107,lp17ccd15df5r133,lp17ccd15df5r134,lp17ccd15df5r135,lp17ccd15df5r77,lp17ccd15df5r136],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp17ccd15df5k8:FQ.allOk 9 lp17ccd15df5c8=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c9:List FQ.C:=[⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r40,lp17ccd15df5r132,lp17ccd15df5r107,lp17ccd15df5r133,lp17ccd15df5r137,lp17ccd15df5r77,lp17ccd15df5r138,lp17ccd15df5r139,lp17ccd15df5r140],[20,192,8,20,40,15,4,40,16,4,220]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r31,lp17ccd15df5r141,lp17ccd15df5r142,lp17ccd15df5r143,lp17ccd15df5r144,lp17ccd15df5r145,lp17ccd15df5r146,lp17ccd15df5r147,lp17ccd15df5r148,lp17ccd15df5r149],[20,40,20,40,15,4,40,4,192,16,220]⟩]
private theorem lp17ccd15df5k9:FQ.allOk 10 lp17ccd15df5c9=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c10:List FQ.C:=[⟨[lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r150,lp17ccd15df5r151,lp17ccd15df5r152,lp17ccd15df5r153,lp17ccd15df5r154,lp17ccd15df5r155,lp17ccd15df5r156,lp17ccd15df5r157,lp17ccd15df5r158,lp17ccd15df5r159],[21,30,21,55,180,140,-30,3,49,19,12,3]⟩,⟨[lp17ccd15df5r21,lp17ccd15df5r22,lp17ccd15df5r79,lp17ccd15df5r160,lp17ccd15df5r153,lp17ccd15df5r161,lp17ccd15df5r162,lp17ccd15df5r163,lp17ccd15df5r164,lp17ccd15df5r25,lp17ccd15df5r158,lp17ccd15df5r165],[20,192,40,20,40,15,4,40,4,192,16,220]⟩,⟨[lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r150,lp17ccd15df5r151,lp17ccd15df5r152,lp17ccd15df5r166,lp17ccd15df5r153,lp17ccd15df5r154,lp17ccd15df5r155,lp17ccd15df5r167,lp17ccd15df5r168,lp17ccd15df5r130],[292,80,292,92,316,80,584,-139,8,8,32,236]⟩]
private theorem lp17ccd15df5k10:FQ.allOk 11 lp17ccd15df5c10=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c11:List FQ.C:=[⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r171,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r180,lp17ccd15df5r181,lp17ccd15df5r182,lp17ccd15df5r183],[1,30000000000,8128902014,3200,1099095801,100,545261953,813912350,5757130577,9476105045,5757127377,9242871123,-5015286022,1008593595,458371876,371717383]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r171,lp17ccd15df5r172,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r180,lp17ccd15df5r181,lp17ccd15df5r182,lp17ccd15df5r184,lp17ccd15df5r185],[1,30000000000,8128902014,3200,1099095801,545261953,813912350,5757130577,9476105045,5757127377,9242871123,-5015286022,1008593595,458371876,100,371717383]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r189,lp17ccd15df5r190,lp17ccd15df5r191,lp17ccd15df5r192,lp17ccd15df5r193,lp17ccd15df5r194,lp17ccd15df5r195],[12,360000000000,12103123140,322174576584,13189149612,1200,6543143436,9766948200,56995687412,106269166852,293713242540,4645517024,182798750664,41881074633,5500462512,4460608596]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r189,lp17ccd15df5r190,lp17ccd15df5r191,lp17ccd15df5r192,lp17ccd15df5r193,lp17ccd15df5r194,lp17ccd15df5r184,lp17ccd15df5r185],[12,360000000000,12103123140,322174576584,13189149612,6543143436,9766948200,56995687412,106269166852,293713242540,4645517024,182798750664,41881074633,5500462512,1200,4460608596]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r189,lp17ccd15df5r190,lp17ccd15df5r191,lp17ccd15df5r192,lp17ccd15df5r194,lp17ccd15df5r196,lp17ccd15df5r197],[12,360000000000,12103123140,322174576584,13189149612,1200,6543143436,9766948200,56995687412,106269166852,293713242540,4645517024,182798750664,5500462512,37420466037,4460608596]⟩]
private theorem lp17ccd15df5k11:FQ.allOk 15 lp17ccd15df5c11=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c12:List FQ.C:=[⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r203,lp17ccd15df5r204,lp17ccd15df5r205],[2,60000000000,2017187190,8624136686,296543488,2198191602,200,13499590560,5765085336,24234911664,5452619530,48777064282,-13412888471,916743752,1090523906,743434766,2734270924]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r203,lp17ccd15df5r204,lp17ccd15df5r208,lp17ccd15df5r205],[62,1860000000000,62532802890,724827660014,2463619752716,68143939662,6200,22123727246,783387618872,1378422164486,80536296446,-238809724633,28419056312,11682513840,23046477746,373302592530,369570082190]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r198,lp17ccd15df5r209,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r210,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r204,lp17ccd15df5r211,lp17ccd15df5r115],[6,180000000000,6051561570,29444241462,3271571718,6594574806,600,3271571718,46595136152,6989922400,37321252366,52678738634,-14066091669,2750231256,2230304298,4883474100,42037463920]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r203,lp17ccd15df5r204,lp17ccd15df5r212,lp17ccd15df5r213,lp17ccd15df5r214,lp17ccd15df5r215],[2,60000000000,2017187190,106730034665,227646711140,2198191602,200,143823352570,11858889185,-26225427781,916743752,2371777837,743434766,6748680074,7859286648,22467253370,1281253931]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r203,lp17ccd15df5r204,lp17ccd15df5r212,lp17ccd15df5r214,lp17ccd15df5r216],[82,2460000000000,82704674790,786202244791,2951774398564,90125855682,8200,3929643324,2705887076282,87355659199,-277524944249,37586493832,16685203175,30480825406,1074413477806,1082272764454,24096633647]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r203,lp17ccd15df5r204,lp17ccd15df5r211,lp17ccd15df5r217],[62,1860000000000,62532802890,724827660014,2463619752716,68143939662,6200,22123727246,783387618872,1378422164486,80536296446,-238809724633,28419056312,11682513840,23046477746,3732510340,746605185060]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r204,lp17ccd15df5r218],[2,60000000000,2017187190,24040858528,14680006110,2198191602,200,1090523906,11682513840,13605404522,22573764822,1090523906,6817254884,-4688697223,916743752,743434766,1627824700]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r207,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r203,lp17ccd15df5r184,lp17ccd15df5r185],[4,120000000000,4034374380,61202935596,22729498185,4396383204,1367135462,1866255170,25463769109,65137692689,5436697212,26200840723,-15888693246,1833487504,813912350,400,1486869532]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r220,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r221,lp17ccd15df5r203,lp17ccd15df5r204],[6,180000000000,6051561570,47447634464,219528268287,13606242789,10909383816,6594574806,600,16357858590,15058557156,169723517298,-26567310793,2750231256,683567731,1220868525,2230304298]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r220,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r221,lp17ccd15df5r203,lp17ccd15df5r184,lp17ccd15df5r185],[6,180000000000,6051561570,47447634464,219528268287,13606242789,10909383816,6594574806,16357858590,15058557156,169723517298,-26567310793,2750231256,683567731,1220868525,600,2230304298]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r221,lp17ccd15df5r224,lp17ccd15df5r204],[12,360000000000,12103123140,40175355784,35540818044,13189149612,1200,209061835416,9766948200,51935881944,125265331392,117367316304,-97300762735,5500462512,2181047812,241777552596,4460608596]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r221,lp17ccd15df5r224,lp17ccd15df5r184,lp17ccd15df5r185],[12,360000000000,12103123140,40175355784,35540818044,13189149612,209061835416,9766948200,51935881944,125265331392,117367316304,-97300762735,5500462512,2181047812,241777552596,1200,4460608596]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r226,lp17ccd15df5r204,lp17ccd15df5r227],[2,60000000000,2017187190,4975600501,1403773032,31497762592,19561219384,2198191602,200,15233229222,51201497826,-7960268941,916743752,13605404522,545261953,743434766,5452619530]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r228],[2,60000000000,2017187190,33561234884,35546609090,8655980324,2198191602,200,5452619530,15233229222,4048846498,51201497826,-7960268941,916743752,13605404522,743434766,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r229,lp17ccd15df5r230],[20,600000000000,20171871900,51887030000,123090440920,21981916020,2000,95014660280,39322074320,113010217900,212933267100,-79602689410,9167437520,23043827320,7434347660,2024423249,3428196281]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r204,lp17ccd15df5r232],[2,60000000000,2017187190,13154529796,13736130970,4048846498,11382290089,2198191602,200,15233229222,34843639236,-7960268941,916743752,13605404522,8178929295,743434766,545261953]⟩]
private theorem lp17ccd15df5k12:FQ.allOk 16 lp17ccd15df5c12=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c13:List FQ.C:=[⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r233],[12,360000000000,12103123140,33614818868,24293078988,109052582600,13189149612,1200,21810478120,83084641628,8314733704,176346118236,-47761613646,5500462512,73317693428,4460608596,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r234],[24,720000000000,24206246280,26991488832,121212615400,48586157976,234734632608,26378299224,2400,21810478120,182798750664,396313192712,-95523227292,11000925024,163264854264,8921217192,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r226,lp17ccd15df5r184,lp17ccd15df5r185],[2,60000000000,2017187190,4975600501,35546609090,4048846498,8655980324,2198191602,5452619530,15233229222,51201497826,-7960268941,916743752,13605404522,545261953,200,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r235,lp17ccd15df5r227],[2,60000000000,2017187190,13763507090,1403773032,19561219384,2198191602,200,15233229222,35452616530,15748881296,-7960268941,916743752,13605404522,743434766,545261953,5452619530]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r228],[2,60000000000,2017187190,11739083841,4048846498,8655980324,2198191602,200,5452619530,15233229222,33428193281,17773304545,-7960268941,916743752,13605404522,743434766,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r229,lp17ccd15df5r230],[20,600000000000,20171871900,149033955920,21981916020,2000,95014660280,65265589320,87066702900,212933267100,-79602689410,9167437520,48987342320,7434347660,25943515000,2024423249,3428196281]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r237,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r232],[20,600000000000,20171871900,215044063340,21981916020,2000,152332292220,299999970000,7947957380,-79602689410,9167437520,136054045220,21056595480,2024423249,7434347660,7990170605,3428196281]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r233],[12,360000000000,12103123140,16985351460,24293078988,117367316304,13189149612,1200,21810478120,91399375332,176346118236,-47761613646,5500462512,81632427132,4460608596,8314733704,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r238,lp17ccd15df5r227],[2,60000000000,2017187190,1403773032,29857481150,2198191602,200,14624251928,608977294,29391019706,-7960268941,916743752,12996427228,743434766,2594351500,545261953,5452619530]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r229,lp17ccd15df5r230],[20,600000000000,20171871900,34826681160,201273977660,21981916020,2000,60187979120,152332292220,282586629420,-79602689410,9167437520,136054045220,7434347660,43356855580,283089191,5169530339]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r237,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r232],[20,600000000000,20171871900,15895914760,215044063340,21981916020,2000,152332292220,307947927380,-79602689410,9167437520,136054045220,21056595480,2024423249,7434347660,42213225,3428196281]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r220,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r237,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r239],[220,6600000000000,221890590900,105696850000,2666265459380,241801076220,22000,1620847257960,36538637640,3281730351180,-875629583510,100841812720,1441786540960,29380430121,81777824260,426191042665,30598384709]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r237,lp17ccd15df5r204,lp17ccd15df5r236,lp17ccd15df5r240,lp17ccd15df5r227],[130,3900000000000,131117167350,1721006767570,142882454130,13000,925750366640,64409532790,1885590272210,-517417481165,59588343880,819941761140,620650217,48323259790,68077847165,5803562788,250762018030]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r241],[24,720000000000,24206246280,26991488832,121212615400,48586157976,234734632608,26378299224,2400,21810478120,182798750664,396313192712,-95523227292,11000925024,163264854264,8921217192,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r242,lp17ccd15df5r235],[2,60000000000,2017187190,29512388386,1403773032,31497762592,8655980324,2198191602,200,15233229222,51201497826,-7960268941,916743752,13605404522,743434766,5452619530,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r242,lp17ccd15df5r238],[2,60000000000,2017187190,2381156936,16357890590,2198191602,200,12731786944,1403773032,1799555762,29391019706,-7960268941,916743752,11103962244,743434766,5452619530,545261953]⟩]
private theorem lp17ccd15df5k13:FQ.allOk 16 lp17ccd15df5c13=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c14:List FQ.C:=[⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r209,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r210,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r237,lp17ccd15df5r204,lp17ccd15df5r239],[10,300000000000,10085935950,7947957380,100920738970,5264148870,10990958010,1000,11865441570,76166146110,153973963690,-39801344705,4583718760,68027022610,1275419068,3717173830,1450890697]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r210,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r204,lp17ccd15df5r242,lp17ccd15df5r240],[12,360000000000,12103123140,105328681298,13189149612,1200,4660869940,85262910700,6136464632,173863517368,-47761613646,5500462512,75495962500,1241300434,4460608596,24293078988,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r204,lp17ccd15df5r242,lp17ccd15df5r241],[24,720000000000,24206246280,215808976,19075097712,221346792680,26378299224,2400,182798750664,369537512856,-95523227292,11000925024,163264854264,13387839928,8921217192,48586157976,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r237,lp17ccd15df5r184,lp17ccd15df5r185],[2,60000000000,2017187190,8178897295,6856392562,16094006060,2198191602,16357858590,1627824700,30466458444,30466458444,7580541586,-7960268941,916743752,545261953,200,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r210,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r243,lp17ccd15df5r204],[2,60000000000,2017187190,13736130970,4048878498,2198191602,200,7333411591,15233229222,4048846498,34843639236,-7960268941,916743752,13605404522,8178929295,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r210,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r243,lp17ccd15df5r184,lp17ccd15df5r185],[2,60000000000,2017187190,13736130970,4048878498,2198191602,7333411591,15233229222,4048846498,34843639236,-7960268941,916743752,13605404522,8178929295,545261953,200,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r235,lp17ccd15df5r227],[2,60000000000,2017187190,29512388386,1403773032,31497762592,19561219384,2198191602,200,15233229222,51201497826,-7960268941,916743752,13605404522,743434766,545261953,5452619530]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r244,lp17ccd15df5r204,lp17ccd15df5r232],[22,660000000000,22189059090,82911058399,102023864900,215173413224,24180107622,2200,167565521442,28179452888,366922173006,-87562958351,10084181272,149659449742,1635785859,8177782426,4362095624]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r233],[12,360000000000,12103123140,15978345284,16985351460,117367316304,13189149612,1200,21810478120,91399375332,24293078988,176346118236,-47761613646,5500462512,81632427132,4460608596,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r234],[24,720000000000,24206246280,75577646808,121212615400,234734632608,26378299224,2400,21810478120,182798750664,48586157976,396313192712,-95523227292,11000925024,163264854264,8921217192,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r238,lp17ccd15df5r227],[2,60000000000,2017187190,1403773032,5188703000,27263129650,2198191602,200,12029900428,3203328794,29391019706,-7960268941,916743752,10402075728,743434766,545261953,5452619530]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r200,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r228],[2,60000000000,2017187190,15787930339,8655980324,2198191602,200,5452619530,15233229222,4048846498,33428193281,17773304545,-7960268941,916743752,13605404522,743434766,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r229,lp17ccd15df5r230],[30,900000000000,30257807850,21325436050,297645879280,32972874030,3000,86016881470,228498438330,56505108950,432410118550,-119404034115,13751156280,204081067830,11151521490,211379426,7967549869]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r244,lp17ccd15df5r204,lp17ccd15df5r232],[22,660000000000,22189059090,54731605511,102023864900,28179452888,215173413224,24180107622,2200,167565521442,366922173006,-87562958351,10084181272,149659449742,1635785859,8177782426,4362095624]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r244,lp17ccd15df5r204,lp17ccd15df5r239],[22,660000000000,22189059090,82911058399,102023864900,215173413224,24180107622,2200,167565521442,28179452888,366922173006,-87562958351,10084181272,149659449742,1635785859,8177782426,4362095624]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r244,lp17ccd15df5r204,lp17ccd15df5r240,lp17ccd15df5r227],[250,7500000000000,252148398750,229373093130,3204490317485,274773950250,25000,1663692927075,240460725675,3624225445890,-995033617625,114592969000,1460214839575,620650217,92929345750,11256182318,499899310080]⟩]
private theorem lp17ccd15df5k14:FQ.allOk 16 lp17ccd15df5c14=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c15:List FQ.C:=[⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r233],[12,360000000000,12103123140,16985351460,15978345284,117367316304,13189149612,1200,21810478120,91399375332,8314733704,176346118236,-47761613646,5500462512,81632427132,4460608596,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r221,lp17ccd15df5r244,lp17ccd15df5r184,lp17ccd15df5r185],[100,3000000000000,100859359500,301214415895,900617365190,109909580100,1540700667970,81391235000,432799016200,1043877761600,978060969200,-374296886160,45837187600,4743312178,20148129383,10000,37171738300]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r230],[2,60000000000,2017187190,845517704,2830891910,19561219384,2198191602,200,5452619530,15233229222,4048846498,29391019706,-7960268941,916743752,13605404522,743434766,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r245,lp17ccd15df5r204,lp17ccd15df5r232],[20,600000000000,20171871900,98423399285,137361309700,195612193840,21981916020,2000,152332292220,40488464980,348436392360,-79602689410,9167437520,136054045220,1635785859,7434347660,3816833671]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r204,lp17ccd15df5r230],[2,60000000000,2017187190,2830891910,845517704,19561219384,2198191602,200,5452619530,15233229222,3203328794,29391019706,-7960268941,916743752,13605404522,743434766,545261953]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r245,lp17ccd15df5r204,lp17ccd15df5r232],[20,600000000000,20171871900,57934934305,137361309700,40488464980,195612193840,21981916020,2000,152332292220,348436392360,-79602689410,9167437520,136054045220,1635785859,7434347660,3816833671]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r245,lp17ccd15df5r204,lp17ccd15df5r239],[20,600000000000,20171871900,57934934305,137361309700,40488464980,195612193840,21981916020,2000,152332292220,348436392360,-79602689410,9167437520,136054045220,1635785859,7434347660,3816833671]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r187,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r225,lp17ccd15df5r245,lp17ccd15df5r204,lp17ccd15df5r240,lp17ccd15df5r227],[190,5700000000000,191632783050,182764393730,2441122623285,208828202190,19000,1260682723275,186474052815,2754907859050,-756225549395,87090656440,1106039376775,620650217,70626302770,8529872553,384640417310]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r201,lp17ccd15df5r202,lp17ccd15df5r221,lp17ccd15df5r245,lp17ccd15df5r184,lp17ccd15df5r185],[240,7200000000000,242062462800,702766468765,1919704123860,263782992240,4181236708320,195338964000,1038717638880,2505306627840,2347346326080,-938608785550,110009250240,3324697474,60444388149,24000,89212171920]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r200,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r203,lp17ccd15df5r248],[4,120000000000,4034374380,61202935596,22729498185,4396383204,400,1367135462,1866255170,25463769109,65137692689,5436697212,26200840723,-15888693246,1833487504,813912350,1486869532]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r220,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r221,lp17ccd15df5r203,lp17ccd15df5r248],[6,180000000000,6051561570,47447634464,219528268287,13606242789,10909383816,6594574806,600,16357858590,15058557156,169723517298,-26567310793,2750231256,683567731,1220868525,2230304298]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r221,lp17ccd15df5r224,lp17ccd15df5r248],[12,360000000000,12103123140,40175355784,35540818044,13189149612,1200,209061835416,9766948200,51935881944,125265331392,117367316304,-97300762735,5500462512,2181047812,241777552596,4460608596]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r225,lp17ccd15df5r226,lp17ccd15df5r248],[2,60000000000,2017187190,4975600501,35546609090,4048846498,8655980324,2198191602,200,5452619530,15233229222,51201497826,-7960268941,916743752,13605404522,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r237,lp17ccd15df5r248],[2,60000000000,2017187190,8178897295,6856392562,16094006060,2198191602,200,16357858590,1627824700,30466458444,30466458444,7580541586,-7960268941,916743752,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r210,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r243,lp17ccd15df5r248],[2,60000000000,2017187190,13736130970,4048878498,2198191602,200,7333411591,15233229222,4048846498,34843639236,-7960268941,916743752,13605404522,8178929295,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r221,lp17ccd15df5r244,lp17ccd15df5r248],[100,3000000000000,100859359500,301214415895,900617365190,109909580100,10000,1540700667970,81391235000,432799016200,1043877761600,978060969200,-374296886160,45837187600,4743312178,20148129383,37171738300]⟩]
private theorem lp17ccd15df5k15:FQ.allOk 16 lp17ccd15df5c15=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c16:List FQ.C:=[⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r246,lp17ccd15df5r247,lp17ccd15df5r221,lp17ccd15df5r245,lp17ccd15df5r248],[240,7200000000000,242062462800,702766468765,1919704123860,263782992240,24000,4181236708320,195338964000,1038717638880,2505306627840,2347346326080,-938608785550,110009250240,3324697474,60444388149,89212171920]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r207,lp17ccd15df5r177,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r199,lp17ccd15df5r200,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r203,lp17ccd15df5r248],[4,120000000000,4034374380,61202935596,22729498185,4396383204,400,1367135462,1866255170,25463769109,65137692689,5436697212,26200840723,15888693246,1833487504,813912350,1486869532]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r220,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r221,lp17ccd15df5r203,lp17ccd15df5r248],[6,180000000000,6051561570,47447634464,219528268287,13606242789,10909383816,6594574806,600,16357858590,15058557156,169723517298,26567310793,2750231256,683567731,1220868525,2230304298]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r221,lp17ccd15df5r224,lp17ccd15df5r248],[12,360000000000,12103123140,40175355784,35540818044,13189149612,1200,209061835416,9766948200,51935881944,125265331392,117367316304,97300762735,5500462512,2181047812,241777552596,4460608596]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r187,lp17ccd15df5r179,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r225,lp17ccd15df5r226,lp17ccd15df5r248],[2,60000000000,2017187190,4975600501,35546609090,4048846498,8655980324,2198191602,200,5452619530,15233229222,51201497826,7960268941,916743752,13605404522,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r178,lp17ccd15df5r179,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r237,lp17ccd15df5r248],[2,60000000000,2017187190,8178897295,6856392562,16094006060,2198191602,200,16357858590,1627824700,30466458444,30466458444,7580541586,7960268941,916743752,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r40,lp17ccd15df5r198,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r210,lp17ccd15df5r187,lp17ccd15df5r190,lp17ccd15df5r179,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r225,lp17ccd15df5r231,lp17ccd15df5r243,lp17ccd15df5r248],[2,60000000000,2017187190,13736130970,4048878498,2198191602,200,7333411591,15233229222,4048846498,34843639236,7960268941,916743752,13605404522,8178929295,545261953,743434766]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r221,lp17ccd15df5r244,lp17ccd15df5r248],[100,3000000000000,100859359500,301214415895,900617365190,109909580100,10000,1540700667970,81391235000,432799016200,1043877761600,978060969200,374296886160,45837187600,4743312178,20148129383,37171738300]⟩,⟨[lp17ccd15df5r169,lp17ccd15df5r170,lp17ccd15df5r186,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r173,lp17ccd15df5r223,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r190,lp17ccd15df5r178,lp17ccd15df5r249,lp17ccd15df5r250,lp17ccd15df5r221,lp17ccd15df5r245,lp17ccd15df5r248],[240,7200000000000,242062462800,702766468765,1919704123860,263782992240,24000,4181236708320,195338964000,1038717638880,2505306627840,2347346326080,938608785550,110009250240,3324697474,60444388149,89212171920]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r253,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r255,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r259,lp17ccd15df5r260],[12,12103123140,15887930276,375887894276,241777552596,13189149612,1200,104485662204,360000000000,471765164052,2181047812,5500462512,118222699404,4460608596,147063861492,66286817460,2626017431]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r255,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r259,lp17ccd15df5r261,lp17ccd15df5r262],[6,6051561570,7943965138,187943947138,6594574806,600,52242831102,180000000000,477660134622,1090523906,2750231256,180000126000,2230304298,73531930746,33143408730,120888776298,28909185359]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r255,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r259,lp17ccd15df5r263,lp17ccd15df5r262],[6,6051561570,7943965138,187943947138,6594574806,600,52242831102,180000000000,477660134622,1090523906,2750231256,180000126000,2230304298,73531930746,33143408730,120888776298,28909185359]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r219,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r255,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r259,lp17ccd15df5r264,lp17ccd15df5r262],[6,6051561570,7943965138,187943947138,6594574806,600,52242831102,180000000000,477660134622,1090523906,2750231256,180000126000,2230304298,73531930746,33143408730,120888776298,28909185359]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r222,lp17ccd15df5r253,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r259,lp17ccd15df5r266,lp17ccd15df5r262],[4,4034374380,227391481528,36971561292,4396383204,400,30466458444,120000000000,459279954220,119999988000,1833487504,190420016236,1486869532,27210809044,129487099348,2181047812,2759740543]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r219,lp17ccd15df5r253,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r255,lp17ccd15df5r256,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r267,lp17ccd15df5r260],[12,12103123140,139442495468,241777552596,13189149612,1200,53318277640,102334769128,360000000000,235319765244,118222699404,2181047812,5500462512,4460608596,95896476928,51935881944,2626017431]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r269,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r257,lp17ccd15df5r271],[1,1008593595,5913811652,1981867640,3080963441,100,545261953,1453162741,813912350,12152241781,30000000000,56238365763,5523901455,286657015,458371876,18314192663,371717383]⟩]
private theorem lp17ccd15df5k16:FQ.allOk 16 lp17ccd15df5c16=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c17:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r269,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r265,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r257,lp17ccd15df5r272,lp17ccd15df5r273,lp17ccd15df5r271],[1,1008593595,5913811652,1981867640,3080963441,100,545261953,1453162741,813912350,12152241781,5523901455,286657015,458371876,18314192663,56238365763,-30000000000,371717383]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r269,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r265,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r257,lp17ccd15df5r274,lp17ccd15df5r275,lp17ccd15df5r271],[1,1008593595,5913811652,1981867640,3080963441,100,545261953,1453162741,813912350,12152241781,5523901455,286657015,458371876,18314192663,-46238365763,10000000000,371717383]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r269,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r265,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r257,lp17ccd15df5r276,lp17ccd15df5r277,lp17ccd15df5r271],[1,1008593595,5913811652,1981867640,3080963441,100,545261953,1453162741,813912350,12152241781,5523901455,286657015,458371876,18314192663,26238365763,30000000000,371717383]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r278,lp17ccd15df5r279,lp17ccd15df5r280,lp17ccd15df5r281,lp17ccd15df5r182,lp17ccd15df5r271],[8,5463375046,206846440120,9693014238,800,4362095624,6511298800,108843236176,240000000000,297231457918,57213617240,18485780646,140351614422,11788632345,3666975008,8068748760,2973739064]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r187,lp17ccd15df5r189,lp17ccd15df5r282,lp17ccd15df5r283,lp17ccd15df5r284,lp17ccd15df5r285,lp17ccd15df5r286,lp17ccd15df5r287,lp17ccd15df5r288],[1,30000000000,5523901455,13144184836,1099095801,100,545261953,165769373,648142977,5015298822,4460822223,1409197167,12181604166,10390019563,1008593595,458371876,371717383]⟩]
private theorem lp17ccd15df5k17:FQ.allOk 16 lp17ccd15df5c17=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c18:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r222,lp17ccd15df5r219,lp17ccd15df5r253,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r259,lp17ccd15df5r262],[4,4034374380,17968533236,117818940188,63144135036,4396383204,400,2181047812,27194886726,2181047812,120000000000,267347746764,1833487504,94453912508,1486869532,23939237326,42245186868,578692731]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r253,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r256,lp17ccd15df5r258,lp17ccd15df5r225,lp17ccd15df5r267,lp17ccd15df5r262],[4,4034374380,53120351592,63144135036,4396383204,400,2181047812,6528106268,41333560916,2181047812,120000000000,78439921748,76485379272,1833487504,1486869532,3272456868,52208725640,578692731]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r219,lp17ccd15df5r291,lp17ccd15df5r253,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r289,lp17ccd15df5r189,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r256,lp17ccd15df5r257,lp17ccd15df5r258,lp17ccd15df5r103,lp17ccd15df5r292],[36,36309369420,407273982694,24837664887,98678025280,39567448836,3600,1303064221,16698541387,532118004992,1080000000000,1604050480620,223698117267,16501387536,449045592444,13381825788,449027792039,1627824700]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r293,lp17ccd15df5r256,lp17ccd15df5r294,lp17ccd15df5r258],[10,10085935950,55239014550,77155872622,20529539684,59107725238,56447061726,67438019736,1000,5452619530,8139123500,50777430740,300000000000,415870116326,3712432703,4583718760,109885155978,3717173830]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r294,lp17ccd15df5r271],[10,10085935950,55239014550,77155872622,20529539684,59107725238,56447061726,67438019736,1000,5452619530,8139123500,50777430740,300000000000,415870116326,21180762813,4583718760,109885155978,3717173830]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r294,lp17ccd15df5r272,lp17ccd15df5r273,lp17ccd15df5r271],[10,10085935950,55239014550,77155872622,20529539684,59107725238,56447061726,67438019736,1000,5452619530,8139123500,50777430740,21180762813,4583718760,109885155978,415870116326,-300000000000,3717173830]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r294,lp17ccd15df5r274,lp17ccd15df5r275,lp17ccd15df5r271],[10,10085935950,55239014550,77155872622,20529539684,59107725238,56447061726,67438019736,1000,5452619530,8139123500,50777430740,21180762813,4583718760,109885155978,-315870116326,100000000000,3717173830]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r201,lp17ccd15df5r270,lp17ccd15df5r294,lp17ccd15df5r276,lp17ccd15df5r277,lp17ccd15df5r271],[10,10085935950,55239014550,77155872622,20529539684,59107725238,56447061726,67438019736,1000,5452619530,8139123500,50777430740,21180762813,4583718760,109885155978,115870116326,300000000000,3717173830]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r279,lp17ccd15df5r295,lp17ccd15df5r296,lp17ccd15df5r281,lp17ccd15df5r249,lp17ccd15df5r271],[2,2017187190,54859786446,2198191602,200,1090523906,1627824700,23939237326,1090523906,60000000000,42492417742,34970232768,3272456868,22831905952,31572067518,916743752,7438928479,743434766]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r279,lp17ccd15df5r295,lp17ccd15df5r296,lp17ccd15df5r297,lp17ccd15df5r298,lp17ccd15df5r271],[2,2017187190,54859786446,2198191602,200,1090523906,1627824700,23939237326,1090523906,60000000000,42492417742,34970232768,3272456868,22831905952,31572067518,4688697223,916743752,743434766]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r279,lp17ccd15df5r295,lp17ccd15df5r296,lp17ccd15df5r299,lp17ccd15df5r270,lp17ccd15df5r271],[2,2017187190,54859786446,2198191602,200,1090523906,1627824700,23939237326,1090523906,60000000000,42492417742,34970232768,3272456868,22831905952,31572067518,4688697223,916743752,743434766]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r283,lp17ccd15df5r182,lp17ccd15df5r300,lp17ccd15df5r301,lp17ccd15df5r302,lp17ccd15df5r303],[2,60000000000,2906325482,8921297822,2817107220,5015298822,200,1090523906,1627824700,27210809044,52476731526,8141477428,1146628060,2017187190,916743752,18314192663,18314192663,743434766]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r283,lp17ccd15df5r304,lp17ccd15df5r305,lp17ccd15df5r301,lp17ccd15df5r306,lp17ccd15df5r307],[2,60000000000,2906325482,8921297822,2817107220,5015298822,200,1090523906,1627824700,27210809044,52476731526,8141477428,1146628060,2017187190,916743752,18314192663,18314192663,743434766]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r265,lp17ccd15df5r283,lp17ccd15df5r285,lp17ccd15df5r304,lp17ccd15df5r287,lp17ccd15df5r301,lp17ccd15df5r308,lp17ccd15df5r307],[2,60000000000,2906325482,8921297822,2817107220,5015298822,200,1090523906,1627824700,27210809044,8141477428,1146628060,20780039126,2017187190,916743752,18314192663,18314192663,743434766]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r40,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r309,lp17ccd15df5r310,lp17ccd15df5r311,lp17ccd15df5r246,lp17ccd15df5r182,lp17ccd15df5r312,lp17ccd15df5r271],[6,180000000000,200081166138,112306987730,14982016016,600,3271571718,4883474100,27210809044,96001047230,85103181990,51959773260,66197443586,-79170582304,25947946405,6051561570,2750231256,2230304298]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r176,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r313,lp17ccd15df5r248,lp17ccd15df5r303,lp17ccd15df5r314],[2,60000000000,2017187190,48000,64743549674,2198191602,200,1090523906,1627824700,116390258826,48952239090,77124439054,11047754910,-48952239090,-2507649411,916743752,743434766,67438019736]⟩]
private theorem lp17ccd15df5k18:FQ.allOk 17 lp17ccd15df5c18=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c19:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r313,lp17ccd15df5r248,lp17ccd15df5r303,lp17ccd15df5r315,lp17ccd15df5r214],[6,180000000000,6051561570,120910583834,12973138718,60347214470,66941789276,600,3271571718,4883474100,33143408730,-12973138718,36393839942,25947946405,2750231256,2230304298,132394887172,91399375332]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r269,lp17ccd15df5r188,lp17ccd15df5r184,lp17ccd15df5r311,lp17ccd15df5r313,lp17ccd15df5r248,lp17ccd15df5r303,lp17ccd15df5r316,lp17ccd15df5r317],[10,300000000000,10085935950,55239014550,77155872622,56447061726,67438019736,1000,5452619530,122084401164,30247891056,115870116326,-109885155978,21180762813,4583718760,3717173830,8139123500,109885155978]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r309,lp17ccd15df5r311,lp17ccd15df5r318,lp17ccd15df5r182,lp17ccd15df5r204,lp17ccd15df5r319],[30,900000000000,359318466364,37866195152,45310372052,362942607892,8712636494,3000,16357858590,24417370500,136054045220,347610348978,193601422714,-329655467934,63542288439,30257807850,13751156280,11151521490]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r309,lp17ccd15df5r311,lp17ccd15df5r320,lp17ccd15df5r185,lp17ccd15df5r307,lp17ccd15df5r321,lp17ccd15df5r322],[24,720000000000,24206246280,59571144568,4691314268,308985618972,2400,13086286872,19533896400,108843236176,313072549572,167681959098,-281216509542,53749186617,11000925024,8921217192,300255594018,271102035360]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r320,lp17ccd15df5r185,lp17ccd15df5r307,lp17ccd15df5r323],[9,270000000000,9077342355,82668366982,191368169644,31442213282,41334075491,900,4907357577,7325211150,40816213566,63847457470,-40816213566,11877748935,9382615396,4125346884,3345456447,96800711357]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r329,lp17ccd15df5r330],[6,180000000000,6594574806,600,106040942252,334480685346,307137719062,-60920925495,6051561570,2750231256,3271571718,2230304298,155542209572,214225867724,179999982000,75089283696,8202812772,82729040328]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r331,lp17ccd15df5r330],[24,720000000000,26378299224,2400,292918764656,903173664468,884032739824,-176010496611,24206246280,11000925024,4883474100,8921217192,449909770076,766672530404,719999928000,316762760328,8202812772,388335850716]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r285,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r325,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r329,lp17ccd15df5r332],[4,120000000000,212081884504,10905239060,4396383204,400,41560078252,4034374380,1833487504,2181047812,15132830561,1486869532,33000844880,50312805528,119999988000,50059522464,5468541848,167834430012]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r181,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r333,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r13,lp17ccd15df5r334],[6,180000000000,600,127965862796,78464595476,251751645018,251985025510,-40238665413,6051561570,2750231256,3271571718,2230304298,8202812772,58683658152,52034119204,75089283696,6594574806,217289477930]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r333,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r25],[6,180000000000,89323615134,600,78464595476,251751645018,251985025510,-40238665413,6051561570,2750231256,3271571718,2230304298,127965862796,8202812772,186649520948,179999982000,75089283696,82729040328]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r285,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r325,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r333,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r332],[4,120000000000,212081884504,10905239060,4396383204,400,41560078252,4034374380,1833487504,2181047812,15132830561,1486869532,33000844880,5468541848,50312805528,119999988000,50059522464,167834430012]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r13,lp17ccd15df5r334,lp17ccd15df5r335],[2,60000000000,200,683567731,13766151516,2718348606,26216736338,4152557205,2017187190,916743752,406956175,743434766,25029761232,46233842484,26396896694,2198191602,68003434621,48387615312]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r25,lp17ccd15df5r335],[2,60000000000,54237283105,200,683567731,2718348606,26216736338,4152557205,2017187190,916743752,406956175,743434766,13766151516,38795912748,59999994000,26396896694,52039091503,48387615312]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r285,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r325,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r336,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r13,lp17ccd15df5r332],[4,120000000000,44175490560,2181047812,400,2181047812,41560078252,4034374380,1833487504,6408639313,1486869532,24276653632,3255649400,76485379272,119999988000,54421618088,4396383204,63144135036]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r181,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r327,lp17ccd15df5r336,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r337,lp17ccd15df5r13,lp17ccd15df5r334],[2,60000000000,200,17209729792,6161926882,18485780646,33103892890,-2507649411,2017187190,916743752,743434766,1627824700,30466458444,42790264208,27210809044,1090523906,2198191602,54617935512]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r336,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r337,lp17ccd15df5r25],[2,60000000000,37408205720,200,6161926882,18485780646,33103892890,-2507649411,2017187190,916743752,743434766,17209729792,1627824700,47676188236,59999994000,27210809044,1090523906,35210014118]⟩]
private theorem lp17ccd15df5k19:FQ.allOk 17 lp17ccd15df5c19=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c20:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r338,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r339,lp17ccd15df5r214,lp17ccd15df5r330],[16,480000000000,920387400996,17585532816,1600,5468541848,1400387352996,21746788848,363340017004,1663093958720,-420954563615,16137497520,7333950016,3255649400,5947478128,563578106860,211175173552,1429599162524]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r339,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r340,lp17ccd15df5r332],[256,7680000000000,281368525056,25600,450836686572,4602536814740,711288638572,4082422285272,804032334993,258199960320,117343200256,52090390400,95159650048,2477129403688,3077462417260,3378802776832,363340017004,10190354946980]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r338,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r339,lp17ccd15df5r214,lp17ccd15df5r341,lp17ccd15df5r330],[16,480000000000,1188345951548,17585532816,1600,1668345903548,16278247000,450836686572,2002143553296,-534426806961,16137497520,7333950016,3255649400,5947478128,662011860124,211175173552,5468541848,1927236470692]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r339,lp17ccd15df5r103,lp17ccd15df5r214,lp17ccd15df5r332],[2,60000000000,38795912748,52039091503,2198191602,200,683567731,2718348606,26216736338,4152557205,2017187190,916743752,406956175,743434766,25029761232,59999994000,26396896694,48387615312]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r269,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r338,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r103,lp17ccd15df5r330,lp17ccd15df5r342],[24,720000000000,26378299224,2400,8202812772,316762760328,691635762344,32620183272,263220972076,1367484724360,-279195528635,24206246280,11000925024,4883474100,8921217192,28364165656,735453476636,563578106860]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r269,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r326,lp17ccd15df5r327,lp17ccd15df5r103,lp17ccd15df5r332,lp17ccd15df5r342],[2,60000000000,13766151516,52039091503,2198191602,200,683567731,26396896694,2718348606,26216736338,4152557205,2017187190,916743752,406956175,743434766,59999994000,48387615312,25029761232]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r225,lp17ccd15df5r343,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r344,lp17ccd15df5r330],[4,120000000000,4396383204,400,30466458444,53695794764,148951667780,-22620305881,4034374380,1833487504,27210809044,53695794764,1486869532,129487195348,244115907000,66304193236,2181047812,70420028236]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r285,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r225,lp17ccd15df5r345,lp17ccd15df5r325,lp17ccd15df5r327,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103,lp17ccd15df5r332],[4,120000000000,61589585476,10905239060,4396383204,400,30466458444,41560078252,4034374380,1833487504,27210809044,1090523906,4227591501,1486869532,22095605820,39407566468,119999988000,80592517532]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r225,lp17ccd15df5r346,lp17ccd15df5r343,lp17ccd15df5r345,lp17ccd15df5r327,lp17ccd15df5r339],[4,120000000000,137503115917,4396383204,400,30466458444,105304502147,45748878296,133057834844,-15920537882,4034374380,1833487504,27210809044,20148153383,14695485853,1090523906,1486869532,73966078004]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r222,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r225,lp17ccd15df5r347,lp17ccd15df5r327,lp17ccd15df5r103,lp17ccd15df5r13,lp17ccd15df5r332],[4,120000000000,21525350420,109606924920,8655980324,400,30466458444,-19561219384,2437639484,14570515877,4034374380,1833487504,27210809044,1090523906,1486869532,141810466120,4396383204,121964215036]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r325,lp17ccd15df5r182,lp17ccd15df5r298,lp17ccd15df5r225,lp17ccd15df5r348,lp17ccd15df5r349,lp17ccd15df5r327],[6,180000000000,79900245328,80376742518,6594574806,600,45699687666,260376724518,117587034244,310435303170,212862586742,-40238665413,6051561570,2750231256,40816213566,58683658152,3271571718,2230304298]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r219,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r290,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r299,lp17ccd15df5r350,lp17ccd15df5r326,lp17ccd15df5r271,lp17ccd15df5r328,lp17ccd15df5r157,lp17ccd15df5r103],[18,540000000000,18154684710,46327404363,19783724418,1800,6152109579,79190690082,171559742630,459953675262,420688732138,71499119607,8250693768,3662605575,6690912894,295455106274,362341577198,414481851555]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r299,lp17ccd15df5r350,lp17ccd15df5r326,lp17ccd15df5r271,lp17ccd15df5r339,lp17ccd15df5r103,lp17ccd15df5r214],[2,60000000000,2017187190,54925117852,3651476191,2198191602,200,683567731,16129205104,51105963918,58475146546,7944346623,916743752,406956175,743434766,25029761232,59999994000,26396896694]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r269,lp17ccd15df5r265,lp17ccd15df5r311,lp17ccd15df5r338,lp17ccd15df5r285,lp17ccd15df5r299,lp17ccd15df5r350,lp17ccd15df5r326,lp17ccd15df5r271,lp17ccd15df5r339,lp17ccd15df5r351],[16,480000000000,16137497520,920387400996,17585532816,1600,5468541848,211175173552,1400387352996,21746788848,363340017004,1663093958720,420954563615,7333950016,3255649400,5947478128,563578106860,1429599162524]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r269,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r352,lp17ccd15df5r350,lp17ccd15df5r326,lp17ccd15df5r271,lp17ccd15df5r103,lp17ccd15df5r317,lp17ccd15df5r353],[2,60000000000,2017187190,13766151516,52039091503,2198191602,200,683567731,26396896694,-9796532010,1186975106,7281277359,916743752,406956175,743434766,59999994000,12514880616,60902495928]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r285,lp17ccd15df5r299,lp17ccd15df5r350,lp17ccd15df5r225,lp17ccd15df5r346,lp17ccd15df5r345,lp17ccd15df5r271],[6,180000000000,6051561570,17860988878,18418300210,115864330016,6594574806,600,45699687666,31640278442,73966078004,125620674262,23880806823,2750231256,40816213566,15282419852,1635785859,2230304298]⟩]
private theorem lp17ccd15df5k20:FQ.allOk 17 lp17ccd15df5c20=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c21:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r338,lp17ccd15df5r285,lp17ccd15df5r299,lp17ccd15df5r350,lp17ccd15df5r225,lp17ccd15df5r347,lp17ccd15df5r271],[12,360000000000,12103123140,7127143816,13189149612,1200,91399375332,31420222804,2862450174,-24128366658,98502793889,46566911945,251241348524,47761613646,5500462512,81632427132,3271571718,4460608596]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r299,lp17ccd15df5r350,lp17ccd15df5r225,lp17ccd15df5r348,lp17ccd15df5r349,lp17ccd15df5r271],[6,180000000000,6051561570,79900245328,80376742518,6594574806,600,45699687666,260376724518,117587034244,310435303170,212862586742,40238665413,2750231256,40816213566,58683658152,3271571718,2230304298]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r289,lp17ccd15df5r290,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r285,lp17ccd15df5r270,lp17ccd15df5r355,lp17ccd15df5r326,lp17ccd15df5r271],[6,180000000000,6051561570,26632081248,48978655953,6594574806,600,2050703193,26396896694,64421124074,49754750774,131022401446,22295490308,125365917174,2750231256,23833039869,1220868525,2230304298]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r285,lp17ccd15df5r270,lp17ccd15df5r355,lp17ccd15df5r225,lp17ccd15df5r346,lp17ccd15df5r345,lp17ccd15df5r271],[6,180000000000,6051561570,17860988878,18418300210,115864330016,6594574806,600,45699687666,31640278442,73966078004,125620674262,2750231256,23880806823,40816213566,15282419852,1635785859,2230304298]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r338,lp17ccd15df5r285,lp17ccd15df5r270,lp17ccd15df5r355,lp17ccd15df5r225,lp17ccd15df5r347,lp17ccd15df5r271],[12,360000000000,12103123140,7127143816,13189149612,1200,91399375332,31420222804,2862450174,-24128366658,98502793889,46566911945,251241348524,5500462512,47761613646,81632427132,3271571718,4460608596]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r40,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r187,lp17ccd15df5r265,lp17ccd15df5r324,lp17ccd15df5r311,lp17ccd15df5r285,lp17ccd15df5r270,lp17ccd15df5r355,lp17ccd15df5r225,lp17ccd15df5r348,lp17ccd15df5r349,lp17ccd15df5r271],[6,180000000000,6051561570,79900245328,80376742518,6594574806,600,45699687666,260376724518,117587034244,310435303170,212862586742,2750231256,40238665413,40816213566,58683658152,3271571718,2230304298]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r309,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r356,lp17ccd15df5r273,lp17ccd15df5r204,lp17ccd15df5r319],[3,3025780785,18987236386,37675840016,38420257706,6641192851,5107416212,300,1635785859,2441737050,13605404522,2415532021,-16020936543,21180762813,-90871814397,-90000000000,1375115628,1115152149]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r309,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r274,lp17ccd15df5r275,lp17ccd15df5r204,lp17ccd15df5r319],[3,3025780785,18987236386,37675840016,38420257706,6641192851,5107416212,300,1635785859,2441737050,13605404522,2415532021,-16020936543,21180762813,-60871814397,30000000000,1375115628,1115152149]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r252,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r290,lp17ccd15df5r309,lp17ccd15df5r311,lp17ccd15df5r354,lp17ccd15df5r276,lp17ccd15df5r277,lp17ccd15df5r204,lp17ccd15df5r319],[3,3025780785,18987236386,37675840016,38420257706,6641192851,5107416212,300,1635785859,2441737050,13605404522,2415532021,-16020936543,21180762813,871814397,90000000000,1375115628,1115152149]⟩]
private theorem lp17ccd15df5k21:FQ.allOk 17 lp17ccd15df5c21=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c22:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r283,lp17ccd15df5r182,lp17ccd15df5r300,lp17ccd15df5r357,lp17ccd15df5r358,lp17ccd15df5r303],[20,600000000000,110478029100,154311745244,41059079368,118215450476,28171072200,50152988220,2000,10905239060,16278247000,101554861480,231740232652,84723051252,20171871900,9167437520,54942577989,54942577989,7434347660]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r283,lp17ccd15df5r304,lp17ccd15df5r305,lp17ccd15df5r357,lp17ccd15df5r359,lp17ccd15df5r307],[20,600000000000,110478029100,154311745244,41059079368,118215450476,28171072200,50152988220,2000,10905239060,16278247000,101554861480,231740232652,84723051252,20171871900,9167437520,54942577989,54942577989,7434347660]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r184,lp17ccd15df5r283,lp17ccd15df5r304,lp17ccd15df5r287,lp17ccd15df5r357,lp17ccd15df5r360,lp17ccd15df5r307],[20,600000000000,110478029100,154311745244,41059079368,118215450476,28171072200,50152988220,2000,10905239060,16278247000,101554861480,231740232652,84723051252,20171871900,9167437520,54942577989,54942577989,7434347660]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r170,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r171,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r189,lp17ccd15df5r282,lp17ccd15df5r283,lp17ccd15df5r284,lp17ccd15df5r361,lp17ccd15df5r285,lp17ccd15df5r287,lp17ccd15df5r357,lp17ccd15df5r288],[3,90000000000,16571704365,36767224341,3386231403,3297287403,300,1635785859,2441737050,12103123140,1500970854,3944673696,6004478279,26939477372,3025780785,6963812409,1375115628,3025780785,1115152149]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r188,lp17ccd15df5r254,lp17ccd15df5r265,lp17ccd15df5r283,lp17ccd15df5r362,lp17ccd15df5r272,lp17ccd15df5r363,lp17ccd15df5r364,lp17ccd15df5r301,lp17ccd15df5r308,lp17ccd15df5r365],[2,2906325482,8921297822,2817107220,5015298822,200,1090523906,1627824700,27210809044,60000000000,8141477428,1146628060,2017187190,64237112786,743434766,916743752,15563961407,12059904685,2750231256]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r172,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r187,lp17ccd15df5r189,lp17ccd15df5r282,lp17ccd15df5r254,lp17ccd15df5r265,lp17ccd15df5r283,lp17ccd15df5r284,lp17ccd15df5r272,lp17ccd15df5r363,lp17ccd15df5r364,lp17ccd15df5r366,lp17ccd15df5r367,lp17ccd15df5r365],[1,354977689,15728646719,1099095801,100,545261953,813912350,5015298822,4295052850,30000000000,5168923766,1409197167,9597142283,32118556393,371717383,458371876,1008593595,743434766,1375115628]⟩]
private theorem lp17ccd15df5k22:FQ.allOk 18 lp17ccd15df5c22=true:=by decide +kernel
@[reducible] private noncomputable def lp17ccd15df5c23:List FQ.C:=[⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r283,lp17ccd15df5r182,lp17ccd15df5r361,lp17ccd15df5r272,lp17ccd15df5r368,lp17ccd15df5r369,lp17ccd15df5r357,lp17ccd15df5r370],[20,110478029100,154311745244,41059079368,118215450476,28171072200,50152988220,2000,10905239060,16278247000,101554861480,600000000000,84723051252,7600301791,12571570109,831740232652,7434347660,9167437520,27440265429,27502312560]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r177,lp17ccd15df5r254,lp17ccd15df5r265,lp17ccd15df5r283,lp17ccd15df5r361,lp17ccd15df5r272,lp17ccd15df5r368,lp17ccd15df5r369,lp17ccd15df5r357,lp17ccd15df5r371],[9,43729506967,86497429568,29024650331,12676982490,22568844699,900,4907357577,7325211150,34048370665,34953951003,270000000000,40939557131,26184166602,9077342355,352140028533,3345456447,4125346884,15768255249,12376040652]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r40,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r254,lp17ccd15df5r283,lp17ccd15df5r361,lp17ccd15df5r272,lp17ccd15df5r372,lp17ccd15df5r364,lp17ccd15df5r371,lp17ccd15df5r373,lp17ccd15df5r357],[2,11047802910,13492936250,229431388,8914187636,2817107220,5015298822,200,1090523906,1627824700,10155486148,60000000000,7503185988,2017187190,83306786570,743434766,916743752,2422797843,935928311,4767418446]⟩,⟨[lp17ccd15df5r251,lp17ccd15df5r206,lp17ccd15df5r4,lp17ccd15df5r291,lp17ccd15df5r31,lp17ccd15df5r268,lp17ccd15df5r181,lp17ccd15df5r174,lp17ccd15df5r175,lp17ccd15df5r290,lp17ccd15df5r282,lp17ccd15df5r254,lp17ccd15df5r283,lp17ccd15df5r284,lp17ccd15df5r361,lp17ccd15df5r272,lp17ccd15df5r372,lp17ccd15df5r364,lp17ccd15df5r374,lp17ccd15df5r357],[2,11047802910,14618298401,11394343326,2817107220,5015298822,200,1090523906,1627824700,7675330458,3720233535,60000000000,7503185988,1125362151,2017187190,83306786570,743434766,916743752,1486869532,4767418446]⟩]
private theorem lp17ccd15df5k23:FQ.allOk 19 lp17ccd15df5c23=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofG25663x162:MixRules62 .psi 1024 ⟨27946993183,26847897382,-29999997000,5015298822,19460820723,-24476103545,-4227591501,0,30000000000,30000005000,545261953,813912350,-10390019563,100,1008593595,0,458371876⟩ 371717383:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·have fee73:=pickZero73_0 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp17ccd15df5k11 0 ζ h.q.hc h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp17ccd15df5k11 1 ζ h.q.hc h.q.hi h.q.hs h.bi h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·have fee73:=pickZero73_1 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp17ccd15df5k7 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases step53 T (2049) with d3x0|d3x0
      ·rcases splitGap53 h.modT (by decide) (512) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz ue ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d4x0
       ·exact False.elim (FQ.f2 lp17ccd15df5k1 0 un d3x0 d4x0)
      ·rcases splitGap53 h.modT (by decide) (512) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1 d3x0 d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 2 ζ h.q.hc h.q.hL h.q.hr h.q.ha h.bi h.cz h.pay.floor re ue ezr erz z0x0 z0x1 d2x1 d4x0 d5x0
        ·rcases splitGap53 h.modT (by decide) (514) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 p (1976) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz erz az z0x0 z0x1 d1x1 d2x1 d5x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor erz az z0x0 z0x1 d1x1 d2x1 d5x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ezr erz az z0x0 z0x1 d1x1 d2x1 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d2x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.pay.floor ue ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d3x0)
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 5 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 6 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 8 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 11 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.bi h.cz ut av erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·rcases h.zero67plus with d5x0|d5x0|d5x0|d5x0|⟨d5x0,d5x1⟩|d5x0|d5x0|d5x0
        ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d5x0)
        ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d5x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 12 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 9 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 10 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ue ezr erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 1 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut ezr erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x2 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 5 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases fee73 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k14 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d2x1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp17ccd15df5k0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp17ccd15df5k2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k12 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez erz z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k13 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
  ·have fee73:=pickZero73_2 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp17ccd15df5k7 1 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ue ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k15 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_3 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f8 lp17ccd15df5k7 2 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0)
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d1x0)
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ue ezr erz az hz.hw z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 6 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut ez erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·rcases fee73 with ⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
  ·have fee73:=pickZero73_4 (by decide) z0x0 mix
   try simp only[TSpec62,psiSpec] at fee73
   rcases fee73 with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp17ccd15df5k11 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp17ccd15df5k11 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp17ccd15df5k11 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·have fee73:=LocalBands73.low mix z0x0
   rcases hf with d0x0|d0x0
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (1023) with d3x0|d3x0
      ·rcases step53 p (40909) with d4x0|d4x0
       ·rcases step53 w (-10246) with d5x0|d5x0
        ·exact False.elim (FQ.f7 lp17ccd15df5k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.q.hK h.pay.floor ie d4x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp17ccd15df5k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 0 ζ h.q.hL h.q.he.2 h.q.hv.2 h.q.hK h.bi h.cz h.pay.floor ut av cm hg z0x1 d0x0 d1x1 d2x0 d3x0 d6x0
       ·rcases step53 w (-10246) with d5x0|d5x0
        ·rcases step53 p (40913) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lp17ccd15df5k8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK uk lf d2x0 d3x0 d5x0 d6x0)
         ·rcases step53 w (-10247) with d7x0|d7x0
          ·rcases step53 p (40920) with d8x0|d8x0
           ·exact False.elim (FQ.f9 lp17ccd15df5k8 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK uk lf d2x0 d3x0 d7x0 d8x0)
           ·rcases step53 w (-10248) with d9x0|d9x0
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 9 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 10 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d9x0 d10x0
            ·rcases splitMultiple53 hb0 (by decide) (-49) with d10x0|d10x0
             ·exact False.elim (FQ.f6 lp17ccd15df5k5 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d9x0 d10x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 11 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d7x0 d10x0
          ·rcases splitMultiple53 hb0 (by decide) (-49) with d8x0|d8x0
           ·exact False.elim (FQ.f6 lp17ccd15df5k5 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d7x0 d8x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 12 ζ h.q.hL h.q.hv.1 h.q.hv.2 h.bi h.cz ut cm hg lf z0x1 d0x0 d1x1 d2x0 d3x0 d5x0 d8x0
        ·rcases splitMultiple53 hb0 (by decide) (-49) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp17ccd15df5k5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK d3x0 d5x0 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 13 ζ h.q.hL h.q.he.2 h.q.hK h.bi h.cz ut cm hg ie z0x1 d0x0 d1x1 d2x0 d3x0 d4x0 d6x0
      ·rcases splitMultiple53 hb0 (by decide) (-49) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 14 ζ h.q.hL h.q.hv.2 h.q.hK h.bi h.cz ut uv cm hg ie lf z0x1 d1x1 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 1 ζ h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.floor ut uv av cm hg ie z0x1 d1x1 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 2 ζ h.q.hL h.q.hv.2 h.q.ha h.q.hK h.bi h.cz h.pay.pos h.pay.floor uk cm hg ie z0x1 d0x0 d1x1 d2x1 d2x2
   ·rcases fee73 with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
  ·have fee73:=LocalBands73.one mix z0x0 (by decide)
   rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k16 15 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp17ccd15df5k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k17 0 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k17 1 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k17 2 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases fee73 with ⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp17ccd15df5k0 2 d1x0 d2x0)
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·rcases fee73 with ⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have fee73:=LocalBands73.middle mix z0x0 (by decide) hp
   rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp17ccd15df5k2 1 z0x0 d0x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k17 3 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2 d0x1 d1x2
    ·exact False.elim (FQ.f3 lp17ccd15df5k2 2 d0x0 d1x0)
   ·rcases fee73 with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp17ccd15df5k2 3 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 8 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x2 d0x0 d1x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 9 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2 d0x1
  ·have fee73:=LocalBands73.high mix z0x0 (by decide) (by decide)
   rcases fee73 with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 10 ζ h.q.hL h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1 d0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  rcases h.step hg with g0x0|g0x0
  ·obtain ⟨M,nu,lmu,xmu,nuq,eqn⟩:=commonBands73 (by decide) g0x0 cost mix mix (by decide) (by decide) (by decide)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨⟨wax0,wax1⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,mixCell,_⟩|⟨⟨wax0,wax1,wax2⟩,mixCell,_⟩
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp17ccd15df5k22 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1⟩:=mixCell
      exact False.elim (FQ.f2 lp17ccd15df5k1 1 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp17ccd15df5k22 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 12 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp17ccd15df5k1 2 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp17ccd15df5k22 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·have d2x0:=d0x0
      obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=mixCell
      exact False.elim (FQ.f2 lp17ccd15df5k1 3 hg d1x1 d3x0)
   ·rcases nu with d0x0|d0x0
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f18 lp17ccd15df5k22 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av uk ur hs rv lmu g0x0 wax2 d0x0 d2x2
    ·have d1x0:=d0x0
     obtain ⟨d2x0,d2x1,d2x2⟩:=mixCell
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp17ccd15df5k17 4 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk ur hs rv g0x0 wax0 wax2 d2x2
  ·obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
   obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
   have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp17ccd15df5k23 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp17ccd15df5k23 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm ie hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp17ccd15df5k23 2 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp17ccd15df5k22 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp17ccd15df5k23 3 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs rv lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp17ccd15df5k22 5 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uk ur cm ie hs rv g0x0 y2 y d1x0 d1x1 d2x0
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
  ·have both73:=mainBands73 (by decide) (one g0x0) (mainY g0x0) (mainY g0x0)
   simp only[TSpec62,psiSpec,Mode53.spec,gSpec45,pSpec45] at both73
   rcases both73 with ⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,wax3⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2⟩,fee73,_⟩|⟨⟨wax0,wax1,wax2,_⟩,fee73,_⟩|⟨⟨wax0,wax1⟩,fee73,_⟩
   ·exact False.elim (FQ.f8 lp17ccd15df5k7 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp17ccd15df5k7 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 14 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·rcases fee73 with ⟨d0x0,d0x1⟩
    ·rcases step53 w (1126) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k18 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 d0x1 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 0 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d0x1 d2x1 d2x2
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·rcases fee73 with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (358) with d1x0|d1x0
     ·rcases step53 r (716) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp17ccd15df5k7 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 3 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax2 d0x2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d1x0)
     ·rcases fee73 with ⟨d2x0,d2x1,d2x2,_⟩
      ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
       ·rcases splitGap53 h.modT (by decide) (343) with d4x0|d4x0
        ·rcases step53 r (682) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp17ccd15df5k5 3 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases splitGap53 h.modT (by decide) (342) with d8x0|d8x0
            ·rcases step53 p (1346) with d9x0|d9x0
             ·rcases step53 k (853) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 5 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
              ·exact False.elim (FQ.f10 lp17ccd15df5k9 0 h.q.he.2 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0)
             ·rcases step53 k (853) with d10x0|d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 6 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d10x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 7 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d5x0 d6x0 d7x0 d8x0 d10x0
            ·rcases step53 k (853) with d9x0|d9x0
             ·rcases step53 b (0) with d10x0|d10x0
              ·rcases step53 i (0) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp17ccd15df5k6 1 lm high.eq g0x0 wax0 d3x0 d5x0 d9x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 8 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d7x0 d10x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 9 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 10 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz g0x0 wax1 wax2 d1x1 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0
           ·exact False.elim (FQ.f6 lp17ccd15df5k5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d6x4)
        ·rcases step53 r (682) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp17ccd15df5k5 3 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
           ·rcases step53 p (1310) with d8x0|d8x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·exact False.elim (FQ.f8 lp17ccd15df5k7 6 h.pay.floor high.eq high.w5 g0x0 wax0 d3x0 d5x0 d8x0 d10x0)
              ·rcases step53 T (1379) with d11x0|d11x0
               ·rcases step53 p (1295) with d12x0|d12x0
                ·exact False.elim (FQ.f11 lp17ccd15df5k10 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d11x0 d12x0)
                ·rcases step53 k (852) with d13x0|d13x0
                 ·exact False.elim (FQ.f8 lp17ccd15df5k7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d13x0)
                 ·exact False.elim (FQ.f10 lp17ccd15df5k9 1 h.q.he.2 un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d10x0 d11x0 d13x0)
               ·rcases step53 k (852) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lp17ccd15df5k7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 11 ζ h.q.hc h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d5x0 d6x0 d7x0 d9x0 d10x0 d12x0
             ·rcases step53 T (1379) with d10x0|d10x0
              ·rcases step53 p (1295) with d11x0|d11x0
               ·exact False.elim (FQ.f11 lp17ccd15df5k10 0 h.q.hv.1 un ie lm high.eq g0x0 wax0 d1x1 d3x0 d5x0 d10x0 d11x0)
               ·rcases step53 k (852) with d12x0|d12x0
                ·exact False.elim (FQ.f8 lp17ccd15df5k7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d12x0)
                ·exact False.elim (FQ.f11 lp17ccd15df5k10 1 h.q.he.2 h.bi un high.eq g0x0 wax0 d1x1 d3x0 d8x0 d9x0 d10x0 d12x0)
              ·rcases step53 k (852) with d11x0|d11x0
               ·exact False.elim (FQ.f8 lp17ccd15df5k7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 12 ζ h.q.hc h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0 d9x0 d11x0
            ·rcases step53 b (0) with d9x0|d9x0
             ·rcases step53 i (0) with d10x0|d10x0
              ·rcases step53 k (853) with d11x0|d11x0
               ·exact False.elim (FQ.f7 lp17ccd15df5k6 2 lm high.eq g0x0 wax0 d3x0 d5x0 d10x0 d11x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 13 ζ h.q.hc h.q.hi h.q.ha h.cz h.pay.floor g0x0 wax1 wax2 d2x0 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d9x0 d11x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 14 ζ h.q.hc h.cz ie lm high.eq g0x0 wax0 wax1 wax2 d2x2 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0 d10x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k19 15 ζ h.q.hc h.bi h.cz lm high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
           ·exact False.elim (FQ.f6 lp17ccd15df5k5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d3x0 d7x2)
          ·exact False.elim (FQ.f2 lp17ccd15df5k1 4 un d4x0 d6x4)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 p (1328) with d6x0|d6x0
          ·rcases step53 T (1364) with d7x0|d7x0
           ·rcases step53 k (853) with d8x0|d8x0
            ·exact False.elim (FQ.f11 lp17ccd15df5k10 2 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d6x0 d7x0 d8x0)
            ·linarith only[h.q.hc,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x1,d2x2,d4x0,d5x0,d6x0,d7x0,d8x0]
           ·rcases step53 k (853) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 0 ζ h.q.hc h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 1 ζ h.q.hc h.bi h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d6x0 d8x0
          ·rcases step53 k (853) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 2 ζ h.q.hc h.q.hv.1 h.bi h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
         ·rcases step53 k (853) with d6x0|d6x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
           ·exact False.elim (FQ.f9 lp17ccd15df5k8 2 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d3x0 d6x0 d7x0)
           ·rcases step53 r (684) with d8x0|d8x0
            ·exact False.elim (FQ.f7 lp17ccd15df5k6 3 h.q.hv.1 ya hg ie lm d3x0 d7x0 d8x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 4 ζ h.q.hc h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0 d8x0
          ·rcases step53 r (684) with d7x0|d7x0
           ·exact False.elim (FQ.f5 lp17ccd15df5k4 0 hg high.eq wax0 d5x2 d6x0 d7x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d6x0 d7x0
        ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d4x4)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
      ·rcases step53 r (682) with d3x0|d3x0
       ·exact False.elim (FQ.f7 lp17ccd15df5k6 4 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d3x0)
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·rcases step53 p (3358) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp17ccd15df5k8 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d2x0 d5x0)
         ·rcases step53 k (853) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 6 ζ h.q.hc h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x2 d2x0 d3x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 7 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d1x2 d2x0 d3x0 d4x0 d6x0
        ·exact False.elim (FQ.f7 lp17ccd15df5k6 5 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 8 ζ h.q.hc h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·rcases step53 k (853) with d4x0|d4x0
        ·exact False.elim (FQ.f8 lp17ccd15df5k7 8 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d2x0 d4x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact False.elim (FQ.f4 lp17ccd15df5k3 0 h.q.he.2 h.bi d0x1 d2x0 d3x0)
      ·exact False.elim (FQ.f6 lp17ccd15df5k5 5 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1)
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·rcases fee73 with ⟨d1x0,d1x1,d1x2,_⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (341) with d3x0|d3x0
        ·rcases splitGap53 h.modT (by decide) (855) with d4x0|d4x0
         ·rcases step53 r (682) with d5x0|d5x0
          ·exact False.elim (FQ.f6 lp17ccd15df5k5 3 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
          ·linarith only[h.q.hc,h.q.hL,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,y7,d1x1,d2x1,d3x0,d4x0,d5x0]
         ·rcases step53 r (682) with d5x0|d5x0
          ·exact False.elim (FQ.f6 lp17ccd15df5k5 3 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d5x0)
          ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 11 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.pay.floor av lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d5x0 d6x0
           ·exact False.elim (FQ.f2 lp17ccd15df5k1 5 un d4x0 d6x4)
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor lm high.eq g0x0 wax0 y7 d1x1 d2x1 d3x0 d4x0 d5x0
          ·rcases step53 k (1109) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 13 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d1x1 d2x1 d3x0 d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor um high.eq g0x0 eq7 y7 d1x1 d2x1 d4x0 d5x2 d6x0
         ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d4x4)
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k20 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 0 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact False.elim (FQ.f1 lp17ccd15df5k0 0 d0x0 d1x0)
      ·rcases fee73 with ⟨d2x0,d2x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz ut ie lm high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·rcases fee73 with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 6 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp17ccd15df5k21 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofG25663x162
