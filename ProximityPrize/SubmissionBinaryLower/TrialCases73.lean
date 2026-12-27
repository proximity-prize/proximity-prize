import ProximityPrize.SubmissionBinaryLower.Narrow73
import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp7463d95dbdr0:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lp7463d95dbdr1:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lp7463d95dbdr2:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp7463d95dbdr3:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp7463d95dbdr4:FQ.R:=.lt (.v 0) (.k 0)
private noncomputable def lp7463d95dbdr5:FQ.R:=.le (.mul (4) (.k 32)) (.v 0)
private noncomputable def lp7463d95dbdr6:FQ.R:=.lt (.v 0) (.mul (4) (.k 32))
private noncomputable def lp7463d95dbdr7:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp7463d95dbdr8:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp7463d95dbdr9:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 16))
private noncomputable def lp7463d95dbdr10:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def lp7463d95dbdr11:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 0)
private noncomputable def lp7463d95dbdr12:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp7463d95dbdr13:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 15))
private noncomputable def lp7463d95dbdr14:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 0)
private noncomputable def lp7463d95dbdr15:FQ.R:=.le (.v 0) (.v 1)
private noncomputable def lp7463d95dbdr16:FQ.R:=.le (.v 1) (.k 36)
private noncomputable def lp7463d95dbdr17:FQ.R:=.eq (.v 0) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr18:FQ.R:=.eq (.v 0) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr19:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 2)) (.k 0)
private noncomputable def lp7463d95dbdr20:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def lp7463d95dbdr21:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp7463d95dbdr22:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr23:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 32))
private noncomputable def lp7463d95dbdr24:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr25:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp7463d95dbdr26:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr27:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def lp7463d95dbdr28:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 32)
private noncomputable def lp7463d95dbdr29:FQ.R:=.le (.mul (5) (.k 32)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp7463d95dbdr30:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp7463d95dbdr31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (0) (.k 32))
private noncomputable def lp7463d95dbdr32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (1) (.k 32))
private noncomputable def lp7463d95dbdr33:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr34:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (4) (.k 32))
private noncomputable def lp7463d95dbdr35:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (6) (.k 32))
private noncomputable def lp7463d95dbdr37:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp7463d95dbdr38:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def lp7463d95dbdr39:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def lp7463d95dbdr40:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lp7463d95dbdr41:FQ.R:=.le (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-3) (.k 32))
private noncomputable def lp7463d95dbdr42:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul (-2) (.k 32))
private noncomputable def lp7463d95dbdr43:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def lp7463d95dbdr44:FQ.R:=.le (.v 0) (.k 16)
private noncomputable def lp7463d95dbdr45:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def lp7463d95dbdr46:FQ.R:=.le (.add (.k 36) (.k 1)) (.v 1)
private noncomputable def lp7463d95dbdr47:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 0)) (.v 1))
private noncomputable def lp7463d95dbdr48:FQ.R:=.le (.add (.mul (2) (.v 2)) (.v 3)) (.add (.v 1) (.v 4))
private noncomputable def lp7463d95dbdr49:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp7463d95dbdr50:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 4)) (.v 1))) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr51:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def lp7463d95dbdr52:FQ.R:=.le (.v 4) (.k 33)
private noncomputable def lp7463d95dbdr53:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lp7463d95dbdr54:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 1)
private noncomputable def lp7463d95dbdr55:FQ.R:=.le (.k 32) (.v 0)
private noncomputable def lp7463d95dbdr56:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.v 3))
private noncomputable def lp7463d95dbdr57:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr58:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp7463d95dbdr59:FQ.R:=.le (.v 3) (.k 22)
private noncomputable def lp7463d95dbdr60:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 1))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr61:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp7463d95dbdr62:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 3)) (.v 0)) (.v 4)) (.v 2))
private noncomputable def lp7463d95dbdr63:FQ.R:=.le (.mul (2) (.add (.k 20) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp7463d95dbdr64:FQ.R:=.le (.v 3) (.k 42)
private noncomputable def lp7463d95dbdr65:FQ.R:=.eq (.v 1) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr66:FQ.R:=.eq (.mul (4) (.add (.sub (.v 0) (.v 2)) (.v 1))) (.k 32)
private noncomputable def lp7463d95dbdr67:FQ.R:=.le (.v 2) (.k 36)
private noncomputable def lp7463d95dbdr68:FQ.R:=.le (.add (.mul (2) (.v 4)) (.v 3)) (.add (.v 1) (.v 2))
private noncomputable def lp7463d95dbdr69:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def lp7463d95dbdr70:FQ.R:=.le (.v 0) (.add (.v 1) (.v 2))
private noncomputable def lp7463d95dbdr71:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul (2) (.k 4))
private noncomputable def lp7463d95dbdr72:FQ.R:=.eq (.v 4) (.k 0)
private noncomputable def lp7463d95dbdr73:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp7463d95dbdr74:FQ.R:=.le (.mul (4) (.add (.sub (.v 1) (.v 3)) (.v 2))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr75:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def lp7463d95dbdr76:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 0)) (.v 1)) (.v 3))
private noncomputable def lp7463d95dbdr77:FQ.R:=.le (.v 3) (.k 68)
private noncomputable def lp7463d95dbdr78:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 2))
private noncomputable def lp7463d95dbdr79:FQ.R:=.le (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 2))) (.mul (15) (.k 32))
private noncomputable def lp7463d95dbdr80:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp7463d95dbdr81:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 5))
private noncomputable def lp7463d95dbdr82:FQ.R:=.le (.add (.add (.v 1) (.v 5)) (.v 2)) (.k 1)
private noncomputable def lp7463d95dbdr83:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 0)) (.v 4))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr84:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp7463d95dbdr85:FQ.R:=.le (.k 0) (.add (.add (.v 1) (.v 2)) (.v 3))
private noncomputable def lp7463d95dbdr86:FQ.R:=.le (.add (.add (.v 4) (.v 3)) (.v 0)) (.k 1)
private noncomputable def lp7463d95dbdr87:FQ.R:=.le (.sub (.v 5) (.v 4)) (.mul (2) (.k 3))
private noncomputable def lp7463d95dbdr88:FQ.R:=.le (.mul (4) (.add (.sub (.v 1) (.v 5)) (.v 2))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr89:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp7463d95dbdr90:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp7463d95dbdr91:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def lp7463d95dbdr92:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 5)
private noncomputable def lp7463d95dbdr93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr94:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def lp7463d95dbdr95:FQ.R:=.le (.v 2) (.k 16)
private noncomputable def lp7463d95dbdr96:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp7463d95dbdr97:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr98:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 3)) (.sub (.mul (2) (.v 2)) (.v 5))
private noncomputable def lp7463d95dbdr99:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 4)) (.v 5))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr100:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp7463d95dbdr101:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 4)) (.v 0))
private noncomputable def lp7463d95dbdr102:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul (2) (.k 14))
private noncomputable def lp7463d95dbdr103:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lp7463d95dbdr104:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp7463d95dbdr105:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 3)) (.v 0))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr106:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 11))
private noncomputable def lp7463d95dbdr107:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.v 0))
private noncomputable def lp7463d95dbdr108:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def lp7463d95dbdr109:FQ.R:=.le (.k 32) (.v 3)
private noncomputable def lp7463d95dbdr110:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 5)
private noncomputable def lp7463d95dbdr111:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr112:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 2)) (.v 0))
private noncomputable def lp7463d95dbdr113:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 3))
private noncomputable def lp7463d95dbdr114:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 3))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr115:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp7463d95dbdr116:FQ.R:=.le (.add (.v 1) (.v 2)) (.k 1)
private noncomputable def lp7463d95dbdr117:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 20))
private noncomputable def lp7463d95dbdr118:FQ.R:=.eq (.v 5) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr119:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 3) (.v 1))) (.v 0))
private noncomputable def lp7463d95dbdr120:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.k 1)) (.v 2)) (.v 3)) (.sub (.add (.mul (3) (.v 2)) (.v 4)) (.mul (2) (.v 5)))
private noncomputable def lp7463d95dbdr121:FQ.R:=.le (.v 1) (.sub (.add (.mul (2) (.v 0)) (.v 5)) (.mul (4) (.v 4)))
private noncomputable def lp7463d95dbdr122:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp7463d95dbdr123:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp7463d95dbdr124:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 1)) (.v 2)) (.k 1)) (.v 3)) (.v 4)) (.k 0)
private noncomputable def lp7463d95dbdr125:FQ.R:=.le (.add (.v 5) (.v 0)) (.v 3)
private noncomputable def lp7463d95dbdr126:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 5)) (.mul (4) (.v 0)))
private noncomputable def lp7463d95dbdr127:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 2)
private noncomputable def lp7463d95dbdr128:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 4)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp7463d95dbdr129:FQ.R:=.le (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.mul (4) (.v 1)))
private noncomputable def lp7463d95dbdr130:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp7463d95dbdr131:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 31))
private noncomputable def lp7463d95dbdr132:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp7463d95dbdr133:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 5)))) (.add (.mul (3) (.sub (.v 4) (.v 1))) (.v 0))
private noncomputable def lp7463d95dbdr134:FQ.R:=.eq (.v 5) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr135:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp7463d95dbdr136:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 1)
private noncomputable def lp7463d95dbdr137:FQ.R:=.le (.add (.sub (.mul (4) (.v 4)) (.mul (3) (.v 3))) (.v 5)) (.sub (.mul (2) (.v 0)) (.v 2))
private noncomputable def lp7463d95dbdr138:FQ.R:=.le (.v 0) (.k 14)
private noncomputable def lp7463d95dbdr139:FQ.R:=.eq (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.k 32)
private noncomputable def lp7463d95dbdr140:FQ.R:=.le (.v 2) (.k 13)
private noncomputable def lp7463d95dbdr141:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 5)) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def lp7463d95dbdr142:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def lp7463d95dbdr143:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 22))
private noncomputable def lp7463d95dbdr144:FQ.R:=.eq (.v 3) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr145:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp7463d95dbdr146:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 2))) (.mul (10) (.k 32))
private noncomputable def lp7463d95dbdr147:FQ.R:=.le (.v 3) (.k 61)
private noncomputable def lp7463d95dbdr148:FQ.R:=.le (.add (.k 66) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr149:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 5))
private noncomputable def lp7463d95dbdr150:FQ.R:=.le (.mul (32) (.add (.k 14) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 5)))
private noncomputable def lp7463d95dbdr151:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp7463d95dbdr152:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 5)
private noncomputable def lp7463d95dbdr153:FQ.R:=.le (.mul (2) (.add (.k 15) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lp7463d95dbdr154:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr155:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp7463d95dbdr156:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 6)) (.v 4))) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr157:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 0)))
private noncomputable def lp7463d95dbdr158:FQ.R:=.le (.add (.v 4) (.v 0)) (.k 1)
private noncomputable def lp7463d95dbdr159:FQ.R:=.le (.sub (.v 3) (.v 1)) (.mul (2) (.k 21))
private noncomputable def lp7463d95dbdr160:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 3))
private noncomputable def lp7463d95dbdr161:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def lp7463d95dbdr162:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr163:FQ.R:=.le (.add (.v 2) (.v 3)) (.k 1)
private noncomputable def lp7463d95dbdr164:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 0))
private noncomputable def lp7463d95dbdr165:FQ.R:=.eq (.v 6) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr166:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 0)) (.v 2)) (.mul (4) (.v 3)))
private noncomputable def lp7463d95dbdr167:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 5)
private noncomputable def lp7463d95dbdr168:FQ.R:=.le (.add (.add (.v 6) (.v 1)) (.v 0)) (.k 1)
private noncomputable def lp7463d95dbdr169:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp7463d95dbdr170:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr171:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 0)) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp7463d95dbdr172:FQ.R:=.le (.add (.v 4) (.v 5)) (.k 1)
private noncomputable def lp7463d95dbdr173:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 6)) (.v 3)) (.v 0))
private noncomputable def lp7463d95dbdr174:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def lp7463d95dbdr175:FQ.R:=.eq (.v 6) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr176:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 0)) (.mul (2) (.v 6)))) (.add (.mul (3) (.sub (.v 3) (.v 4))) (.v 2))
private noncomputable def lp7463d95dbdr177:FQ.R:=.le (.add (.v 0) (.k 1)) (.v 1)
private noncomputable def lp7463d95dbdr178:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 0))
private noncomputable def lp7463d95dbdr179:FQ.R:=.le (.add (.v 5) (.v 6)) (.k 1)
private noncomputable def lp7463d95dbdr180:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp7463d95dbdr181:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 4)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def lp7463d95dbdr182:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 0)) (.v 1))) (.mul (0) (.k 32))
private noncomputable def lp7463d95dbdr183:FQ.R:=.le (.add (.v 1) (.k 1)) (.v 2)
private noncomputable def lp7463d95dbdr184:FQ.R:=.le (.add (.v 3) (.v 0)) (.k 1)
private noncomputable def lp7463d95dbdr185:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 5)) (.sub (.mul (2) (.v 6)) (.v 2))
private noncomputable def lp7463d95dbdr186:FQ.R:=.eq (.mul (4) (.add (.sub (.v 6) (.v 1)) (.v 2))) (.mul (1) (.k 32))
private noncomputable def lp7463d95dbdr187:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 7)) (.v 4)) (.v 1))
private noncomputable def lp7463d95dbdr188:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lp7463d95dbdr189:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 6)) (.v 7))
private noncomputable def lp7463d95dbdr190:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def lp7463d95dbdr191:FQ.R:=.le (.v 7) (.k 31)
private noncomputable def lp7463d95dbdr192:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr193:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def lp7463d95dbdr194:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 7))
private noncomputable def lp7463d95dbdr195:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lp7463d95dbdr196:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr197:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.k 32)
private noncomputable def lp7463d95dbdr198:FQ.R:=.le (.v 5) (.k 34)
private noncomputable def lp7463d95dbdr199:FQ.R:=.le (.add (.mul (2) (.v 7)) (.v 6)) (.add (.v 4) (.v 5))
private noncomputable def lp7463d95dbdr200:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.mul (15) (.k 32))
private noncomputable def lp7463d95dbdr201:FQ.R:=.le (.v 3) (.k 66)
private noncomputable def lp7463d95dbdr202:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 5)) (.v 3))
private noncomputable def lp7463d95dbdr203:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp7463d95dbdr204:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 7)) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def lp7463d95dbdr205:FQ.R:=.eq (.v 1) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr206:FQ.R:=.le (.mul (4) (.add (.sub (.v 2) (.v 3)) (.v 4))) (.mul (32) (.k 14))
private noncomputable def lp7463d95dbdr207:FQ.R:=.le (.add (.sub (.mul (4) (.v 5)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 2)) (.v 4))
private noncomputable def lp7463d95dbdr208:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 1)) (.v 0)) (.v 3))
private noncomputable def lp7463d95dbdr209:FQ.R:=.le (.add (.v 6) (.v 5)) (.k 1)
private noncomputable def lp7463d95dbdr210:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 13))
private noncomputable def lp7463d95dbdr211:FQ.R:=.le (.add (.sub (.mul (4) (.v 6)) (.mul (3) (.v 5))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 2))
private noncomputable def lp7463d95dbdr212:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 0)) (.v 2))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr213:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lp7463d95dbdr214:FQ.R:=.le (.add (.v 6) (.v 0)) (.v 5)
private noncomputable def lp7463d95dbdr215:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 6))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 1))
private noncomputable def lp7463d95dbdr216:FQ.R:=.le (.v 4) (.k 28)
private noncomputable def lp7463d95dbdr217:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 4)) (.v 1))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr218:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def lp7463d95dbdr219:FQ.R:=.le (.add (.v 6) (.v 0)) (.k 1)
private noncomputable def lp7463d95dbdr220:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul (2) (.k 14))
private noncomputable def lp7463d95dbdr221:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 5))) (.v 6)) (.sub (.mul (2) (.v 7)) (.v 1))
private noncomputable def lp7463d95dbdr222:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp7463d95dbdr223:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 8)) (.v 3)) (.sub (.add (.mul (3) (.v 8)) (.v 0)) (.mul (2) (.v 5)))
private noncomputable def lp7463d95dbdr224:FQ.R:=.le (.sub (.v 4) (.v 8)) (.mul (2) (.k 14))
private noncomputable def lp7463d95dbdr225:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 4)) (.v 1))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr226:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 14))
private noncomputable def lp7463d95dbdr227:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 3))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp7463d95dbdr228:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 0)) (.v 6))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr229:FQ.R:=.le (.add (.v 3) (.v 2)) (.k 1)
private noncomputable def lp7463d95dbdr230:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp7463d95dbdr231:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def lp7463d95dbdr232:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 8)) (.v 7)) (.v 0))
private noncomputable def lp7463d95dbdr233:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul (2) (.k 10))
private noncomputable def lp7463d95dbdr234:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 4)) (.v 2))
private noncomputable def lp7463d95dbdr235:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lp7463d95dbdr236:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 5))
private noncomputable def lp7463d95dbdr237:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 2)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr238:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul (2) (.k 11))
private noncomputable def lp7463d95dbdr239:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def lp7463d95dbdr240:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 7)) (.v 4))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr241:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp7463d95dbdr242:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 7)) (.v 8)) (.v 5))
private noncomputable def lp7463d95dbdr243:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp7463d95dbdr244:FQ.R:=.eq (.v 7) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr245:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp7463d95dbdr246:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (10) (.k 32))
private noncomputable def lp7463d95dbdr247:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp7463d95dbdr248:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 0))) (.v 7)) (.sub (.mul (2) (.v 8)) (.v 3))
private noncomputable def lp7463d95dbdr249:FQ.R:=.eq (.v 4) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr250:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def lp7463d95dbdr251:FQ.R:=.le (.v 6) (.k 44)
private noncomputable def lp7463d95dbdr252:FQ.R:=.eq (.mul (4) (.add (.sub (.v 8) (.v 6)) (.v 3))) (.mul (10) (.k 32))
private noncomputable def lp7463d95dbdr253:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp7463d95dbdr254:FQ.R:=.le (.add (.v 7) (.v 5)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 8)) (.v 0)) (.mul (3) (.v 6))) (.mul (4) (.v 4))) (.v 5)) (.v 2)) (.v 6))
private noncomputable def lp7463d95dbdr255:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lp7463d95dbdr256:FQ.R:=.le (.mul (4) (.add (.sub (.v 8) (.v 3)) (.v 0))) (.mul (15) (.k 32))
private noncomputable def lp7463d95dbdr257:FQ.R:=.le (.sub (.v 3) (.v 7)) (.mul (2) (.k 33))
private noncomputable def lp7463d95dbdr258:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2495732048) (.sub (.v 0) (.v 1))) (.mul (2495732048) (.v 1))) (.mul (-6722017600) (.v 2))) (.mul (1800908220) (.v 3))) (.mul (1560100580) (.sub (.v 4) (.v 5)))) (.mul (-3361008800) (.v 6))) (.mul (-694823828) (.sub (.v 7) (.v 5)))) (.mul (157869042) (.v 8))) (.mul (134703474) (.v 9))) (.mul (105031525) (.v 10))) (.mul (68781715) (.v 11))) (.mul (29457446) (.v 12))) (.mul (22450579) (.v 13))) (.k 0)
private noncomputable def lp7463d95dbdr259:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp7463d95dbdr260:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp7463d95dbdr261:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp7463d95dbdr262:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp7463d95dbdr263:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp7463d95dbdr264:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp7463d95dbdr265:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp7463d95dbdr266:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp7463d95dbdr267:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr268:FQ.R:=.le (.k 32) (.v 9)
private noncomputable def lp7463d95dbdr269:FQ.R:=.le (.neg (.k 32)) (.v 10)
private noncomputable def lp7463d95dbdr270:FQ.R:=.le (.mul (-2) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr271:FQ.R:=.le (.mul (-4) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr272:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr273:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def lp7463d95dbdr274:FQ.R:=.le (.mul (-8) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr275:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr276:FQ.R:=.le (.mul (-12) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr277:FQ.R:=.le (.mul (3) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr278:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr279:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp7463d95dbdr280:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp7463d95dbdr281:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp7463d95dbdr282:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def lp7463d95dbdr283:FQ.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr284:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def lp7463d95dbdr285:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr286:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp7463d95dbdr287:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7463d95dbdr288:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp7463d95dbdr289:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr290:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp7463d95dbdr291:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp7463d95dbdr292:FQ.R:=.le (.k 1) (.add (.v 3) (.v 0))
private noncomputable def lp7463d95dbdr293:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp7463d95dbdr294:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp7463d95dbdr295:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp7463d95dbdr296:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp7463d95dbdr297:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def lp7463d95dbdr298:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2289481344) (.sub (.v 0) (.v 1))) (.mul (2289481344) (.v 1))) (.mul (-6292660160) (.v 2))) (.mul (1451261700) (.v 3))) (.mul (1695068380) (.sub (.v 4) (.v 5)))) (.mul (-3146330080) (.v 6))) (.mul (-838219644) (.sub (.v 7) (.v 5)))) (.mul (56720072) (.v 8))) (.mul (6443684003840) (.v 9))) (.mul (98322815) (.v 10))) (.mul (30634288) (.v 11))) (.mul (39368898) (.v 12))) (.mul (11924382) (.v 13))) (.k 0)
private noncomputable def lp7463d95dbdr299:FQ.R:=.le (.mul (0) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr300:FQ.R:=.le (.mul (0) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr301:FQ.R:=.le (.mul (-4) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr302:FQ.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr303:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr304:FQ.R:=.le (.mul (-8) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr305:FQ.R:=.le (.mul (-6) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr306:FQ.R:=.le (.mul (-12) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr307:FQ.R:=.le (.mul (2) (.v 5)) (.v 9)
private noncomputable def lp7463d95dbdr308:FQ.R:=.le (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 11)
private noncomputable def lp7463d95dbdr309:FQ.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr310:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def lp7463d95dbdr311:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp7463d95dbdr312:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (256862656) (.sub (.v 0) (.v 1))) (.mul (256862656) (.v 1))) (.mul (-610997440) (.v 2))) (.mul (164655944) (.v 3))) (.mul (140842776) (.sub (.v 4) (.v 5)))) (.mul (-305498720) (.v 6))) (.mul (-92206712) (.sub (.v 7) (.v 5)))) (.mul (12922858) (.v 8))) (.mul (625661378560) (.v 9))) (.mul (5533356) (.v 10))) (.mul (10827372) (.v 11))) (.mul (2674198) (.v 12))) (.mul (1639547) (.v 13))) (.k 0)
private noncomputable def lp7463d95dbdr313:FQ.R:=.le (.mul (2) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr314:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def lp7463d95dbdr315:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp7463d95dbdr316:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp7463d95dbdr317:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp7463d95dbdr318:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr319:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp7463d95dbdr320:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp7463d95dbdr321:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp7463d95dbdr322:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp7463d95dbdr323:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2495732048) (.sub (.v 0) (.v 1))) (.mul (2495732048) (.v 1))) (.mul (-6722017600) (.v 2))) (.mul (1800908220) (.v 3))) (.mul (1560100580) (.sub (.v 4) (.v 5)))) (.mul (-3361008800) (.v 6))) (.mul (-694823828) (.sub (.v 7) (.v 5)))) (.mul (157869042) (.v 8))) (.mul (2947171680) (.v 6))) (.mul (-1228346944) (.v 9))) (.mul (134703474) (.v 10))) (.mul (105031525) (.v 11))) (.mul (68781715) (.v 12))) (.mul (29457446) (.v 13))) (.mul (22450579) (.v 14))) (.k 0)
private noncomputable def lp7463d95dbdr324:FQ.R:=.le (.sub (.mul (2) (.v 9)) (.v 0)) (.v 4)
private noncomputable def lp7463d95dbdr325:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp7463d95dbdr326:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def lp7463d95dbdr327:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr328:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr329:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr330:FQ.R:=.le (.v 9) (.v 4)
private noncomputable def lp7463d95dbdr331:FQ.R:=.le (.sub (.v 9) (.k 32)) (.v 8)
private noncomputable def lp7463d95dbdr332:FQ.R:=.le (.mul (2) (.k 32)) (.v 9)
private noncomputable def lp7463d95dbdr333:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 13)
private noncomputable def lp7463d95dbdr334:FQ.R:=.le (.mul (2) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr335:FQ.R:=.eq (.v 9) (.k 32)
private noncomputable def lp7463d95dbdr336:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp7463d95dbdr337:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr338:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp7463d95dbdr339:FQ.R:=.le (.mul (2) (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr340:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp7463d95dbdr341:FQ.R:=.le (.mul (5) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr342:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr343:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp7463d95dbdr344:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp7463d95dbdr345:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7463d95dbdr346:FQ.R:=.le (.mul (3) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr347:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr348:FQ.R:=.le (.mul (9) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr349:FQ.R:=.le (.mul (15) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr350:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr351:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp7463d95dbdr352:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 3)
private noncomputable def lp7463d95dbdr353:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr354:FQ.R:=.le (.mul (0) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr355:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr356:FQ.R:=.le (.v 3) (.k 20)
private noncomputable def lp7463d95dbdr357:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr358:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr359:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lp7463d95dbdr360:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr361:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr362:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp7463d95dbdr363:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr364:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 9)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp7463d95dbdr365:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr366:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (2289481344) (.sub (.v 0) (.v 1))) (.mul (2289481344) (.v 1))) (.mul (-6292660160) (.v 2))) (.mul (1451261700) (.v 3))) (.mul (1695068380) (.sub (.v 4) (.v 5)))) (.mul (-3146330080) (.v 6))) (.mul (-838219644) (.sub (.v 7) (.v 5)))) (.mul (56720072) (.v 8))) (.mul (2527961344) (.v 6))) (.mul (6443684003840) (.v 9))) (.mul (-952910768) (.v 10))) (.mul (98322815) (.v 11))) (.mul (30634288) (.v 12))) (.mul (39368898) (.v 13))) (.mul (11924382) (.v 14))) (.k 0)
private noncomputable def lp7463d95dbdr367:FQ.R:=.le (.sub (.mul (2) (.v 10)) (.v 0)) (.v 4)
private noncomputable def lp7463d95dbdr368:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 12)
private noncomputable def lp7463d95dbdr369:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (1) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def lp7463d95dbdr370:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr371:FQ.R:=.le (.k 32) (.v 10)
private noncomputable def lp7463d95dbdr372:FQ.R:=.le (.sub (.mul (3) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 12)
private noncomputable def lp7463d95dbdr373:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def lp7463d95dbdr374:FQ.R:=.le (.sub (.v 10) (.k 32)) (.v 8)
private noncomputable def lp7463d95dbdr375:FQ.R:=.eq (.v 10) (.k 32)
private noncomputable def lp7463d95dbdr376:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp7463d95dbdr377:FQ.R:=.le (.mul (4) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr378:FQ.R:=.le (.mul (6) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr379:FQ.R:=.le (.mul (9) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr380:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr381:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 10)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp7463d95dbdr382:FQ.R:=.eq (.v 10) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr383:FQ.R:=.le (.mul (2) (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr384:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (16) (.k 32))
private noncomputable def lp7463d95dbdr385:FQ.R:=.le (.mul (17) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr386:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (256862656) (.sub (.v 0) (.v 1))) (.mul (256862656) (.v 1))) (.mul (-610997440) (.v 2))) (.mul (164655944) (.v 3))) (.mul (140842776) (.sub (.v 4) (.v 5)))) (.mul (-305498720) (.v 6))) (.mul (-92206712) (.sub (.v 7) (.v 5)))) (.mul (12922858) (.v 8))) (.mul (280886656) (.v 6))) (.mul (625661378560) (.v 9))) (.mul (-81962416) (.v 10))) (.mul (5533356) (.v 11))) (.mul (10827372) (.v 12))) (.mul (2674198) (.v 13))) (.mul (1639547) (.v 14))) (.k 0)
private noncomputable def lp7463d95dbdr387:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lp7463d95dbdr388:FQ.R:=.le (.mul (2) (.k 32)) (.v 10)
private noncomputable def lp7463d95dbdr389:FQ.R:=.le (.mul (2) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr390:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr391:FQ.R:=.eq (.v 10) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr392:FQ.R:=.eq (.v 8) (.v 10)
private noncomputable def lp7463d95dbdr393:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr394:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (10) (.k 32))
private noncomputable def lp7463d95dbdr395:FQ.R:=.le (.mul (2) (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr396:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (15) (.k 32))
private noncomputable def lp7463d95dbdr397:FQ.R:=.le (.mul (2) (.add (.k 33) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr398:FQ.R:=.le (.add (.k 68) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr399:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def lp7463d95dbdr400:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp7463d95dbdr401:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul (2) (.k 0))
private noncomputable def lp7463d95dbdr402:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def lp7463d95dbdr403:FQ.R:=.le (.add (.mul (2) (.v 9)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp7463d95dbdr404:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp7463d95dbdr405:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp7463d95dbdr406:FQ.R:=.eq (.v 9) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr407:FQ.R:=.eq (.v 8) (.v 9)
private noncomputable def lp7463d95dbdr408:FQ.R:=.le (.mul (2) (.v 9)) (.mul (3) (.v 8))
private noncomputable def lp7463d95dbdr409:FQ.R:=.eq (.v 9) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr410:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lp7463d95dbdr411:FQ.R:=.le (.mul (4) (.k 32)) (.v 9)
private noncomputable def lp7463d95dbdr412:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp7463d95dbdr413:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def lp7463d95dbdr414:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr415:FQ.R:=.le (.mul (-5) (.k 32)) (.v 13)
private noncomputable def lp7463d95dbdr416:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr417:FQ.R:=.le (.v 15) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr418:FQ.R:=.le (.sub (.v 15) (.mul (2) (.k 32))) (.v 12)
private noncomputable def lp7463d95dbdr419:FQ.R:=.le (.mul (2) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr420:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def lp7463d95dbdr421:FQ.R:=.le (.mul (3) (.k 32)) (.v 14)
private noncomputable def lp7463d95dbdr422:FQ.R:=.le (.v 15) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr423:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 9)) (.k 32))
private noncomputable def lp7463d95dbdr424:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 15)) (.v 4))
private noncomputable def lp7463d95dbdr425:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp7463d95dbdr426:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 14))
private noncomputable def lp7463d95dbdr427:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp7463d95dbdr428:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def lp7463d95dbdr429:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp7463d95dbdr430:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lp7463d95dbdr431:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp7463d95dbdr432:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lp7463d95dbdr433:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lp7463d95dbdr434:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp7463d95dbdr435:FQ.R:=.le (.add (.mul (2) (.v 10)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp7463d95dbdr436:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp7463d95dbdr437:FQ.R:=.le (.mul (-5) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr438:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr439:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 10)) (.k 32))
private noncomputable def lp7463d95dbdr440:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 10)) (.v 15)) (.v 4))
private noncomputable def lp7463d95dbdr441:FQ.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def lp7463d95dbdr442:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 10)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp7463d95dbdr443:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (9) (.k 32))
private noncomputable def lp7463d95dbdr444:FQ.R:=.le (.mul (11) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr445:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def lp7463d95dbdr446:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp7463d95dbdr447:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp7463d95dbdr448:FQ.R:=.le (.mul (2) (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr449:FQ.R:=.le (.mul (2) (.v 10)) (.mul (3) (.v 8))
private noncomputable def lp7463d95dbdr450:FQ.R:=.le (.mul (2) (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7463d95dbdr451:FQ.R:=.le (.mul (4) (.k 32)) (.v 10)
private noncomputable def lp7463d95dbdr452:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 21))
private noncomputable def lp7463d95dbdr453:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp7463d95dbdr454:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 33))
private noncomputable def lp7463d95dbdr455:FQ.R:=.le (.add (.k 61) (.k 1)) (.v 3)
private noncomputable def lp7463d95dbdr456:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 14))
private noncomputable def lp7463d95dbdr457:FQ.R:=.le (.mul (32) (.add (.k 14) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7463d95dbdr458:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp7463d95dbdr459:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lp7463d95dbdr460:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr461:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lp7463d95dbdr462:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 32))) (.v 12)
private noncomputable def lp7463d95dbdr463:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp7463d95dbdr464:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def lp7463d95dbdr465:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lp7463d95dbdr466:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 16))) (.v 13)
private noncomputable def lp7463d95dbdr467:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 15))) (.v 14)
private noncomputable def lp7463d95dbdr468:FQ.R:=.le (.sub (.mul (4) (.v 9)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp7463d95dbdr469:FQ.R:=.le (.mul (4) (.v 9)) (.v 11)
private noncomputable def lp7463d95dbdr470:FQ.R:=.le (.mul (4) (.v 9)) (.v 15)
private noncomputable def lp7463d95dbdr471:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 9)) (.k 32))
private noncomputable def lp7463d95dbdr472:FQ.R:=.le (.mul (4) (.v 9)) (.v 16)
private noncomputable def lp7463d95dbdr473:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 16))) (.v 14)
private noncomputable def lp7463d95dbdr474:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 15))) (.v 13)
private noncomputable def lp7463d95dbdr475:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def lp7463d95dbdr476:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 9)) (.v 16)) (.v 4))
private noncomputable def lp7463d95dbdr477:FQ.R:=.le (.sub (.v 15) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp7463d95dbdr478:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 9)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp7463d95dbdr479:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def lp7463d95dbdr480:FQ.R:=.le (.mul (2) (.v 5)) (.v 16)
private noncomputable def lp7463d95dbdr481:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp7463d95dbdr482:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def lp7463d95dbdr483:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (0) (.v 15))) (.v 14)
private noncomputable def lp7463d95dbdr484:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp7463d95dbdr485:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 17))) (.v 13)
private noncomputable def lp7463d95dbdr486:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7463d95dbdr487:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 9))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7463d95dbdr488:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 11)
private noncomputable def lp7463d95dbdr489:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 32))) (.v 12)
private noncomputable def lp7463d95dbdr490:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul (2) (.v 17))) (.v 14)
private noncomputable def lp7463d95dbdr491:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 16))) (.v 13)
private noncomputable def lp7463d95dbdr492:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 17))) (.v 12)
private noncomputable def lp7463d95dbdr493:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp7463d95dbdr494:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (0) (.v 16))) (.v 14)
private noncomputable def lp7463d95dbdr495:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7463d95dbdr496:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7463d95dbdr497:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (0) (.v 17))) (.v 14)
private noncomputable def lp7463d95dbdr498:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 17))) (.v 13)
private noncomputable def lp7463d95dbdr499:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 18))) (.v 12)
private noncomputable def lp7463d95dbdr500:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp7463d95dbdr501:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 15))) (.v 12)
private noncomputable def lp7463d95dbdr502:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 18))) (.v 13)
private noncomputable def lp7463d95dbdr503:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 10))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def lp7463d95dbdr504:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (2) (.v 15))) (.v 13)
private noncomputable def lp7463d95dbdr505:FQ.R:=.le (.sub (.mul (4) (.v 10)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def lp7463d95dbdr506:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul (0) (.v 18))) (.v 14)
private noncomputable def lp7463d95dbdr507:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul (3) (.v 16))) (.v 12)
@[reducible] private noncomputable def lp7463d95dbdc0:List FQ.C:=[⟨[lp7463d95dbdr0,lp7463d95dbdr1],[1,1]⟩,⟨[lp7463d95dbdr2,lp7463d95dbdr3],[1,1]⟩,⟨[lp7463d95dbdr4,lp7463d95dbdr5],[1,1]⟩,⟨[lp7463d95dbdr5,lp7463d95dbdr6],[1,1]⟩,⟨[lp7463d95dbdr6,lp7463d95dbdr5],[1,1]⟩]
private theorem lp7463d95dbdk0:FQ.allOk 1 lp7463d95dbdc0=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc1:List FQ.C:=[⟨[lp7463d95dbdr7,lp7463d95dbdr8,lp7463d95dbdr2],[1,2,1]⟩,⟨[lp7463d95dbdr9,lp7463d95dbdr10,lp7463d95dbdr11],[1,1,1]⟩,⟨[lp7463d95dbdr2,lp7463d95dbdr10,lp7463d95dbdr12],[1,1,1]⟩,⟨[lp7463d95dbdr13,lp7463d95dbdr10,lp7463d95dbdr14],[1,1,1]⟩,⟨[lp7463d95dbdr15,lp7463d95dbdr16,lp7463d95dbdr17],[1,1,-1]⟩,⟨[lp7463d95dbdr15,lp7463d95dbdr16,lp7463d95dbdr18],[1,1,-1]⟩,⟨[lp7463d95dbdr15,lp7463d95dbdr16,lp7463d95dbdr5],[1,1,1]⟩]
private theorem lp7463d95dbdk1:FQ.allOk 2 lp7463d95dbdc1=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc2:List FQ.C:=[⟨[lp7463d95dbdr19,lp7463d95dbdr20],[4,-1]⟩,⟨[lp7463d95dbdr19,lp7463d95dbdr21],[4,1]⟩,⟨[lp7463d95dbdr19,lp7463d95dbdr22],[-4,1]⟩,⟨[lp7463d95dbdr19,lp7463d95dbdr23],[-4,1]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr21],[1,1]⟩,⟨[lp7463d95dbdr22,lp7463d95dbdr20],[1,-1]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr23],[-1,1]⟩,⟨[lp7463d95dbdr19,lp7463d95dbdr24],[4,-1]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr24],[1,-1]⟩,⟨[lp7463d95dbdr22,lp7463d95dbdr24],[1,-1]⟩,⟨[lp7463d95dbdr23,lp7463d95dbdr24],[1,-1]⟩,⟨[lp7463d95dbdr19,lp7463d95dbdr25],[4,1]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr25],[1,1]⟩,⟨[lp7463d95dbdr22,lp7463d95dbdr25],[1,1]⟩,⟨[lp7463d95dbdr23,lp7463d95dbdr25],[1,1]⟩,⟨[lp7463d95dbdr19,lp7463d95dbdr26],[-4,1]⟩]
private theorem lp7463d95dbdk2:FQ.allOk 3 lp7463d95dbdc2=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc3:List FQ.C:=[⟨[lp7463d95dbdr20,lp7463d95dbdr26],[-1,1]⟩,⟨[lp7463d95dbdr26,lp7463d95dbdr21],[1,1]⟩,⟨[lp7463d95dbdr27,lp7463d95dbdr24],[1,-1]⟩,⟨[lp7463d95dbdr27,lp7463d95dbdr25],[1,1]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr27],[-1,1]⟩,⟨[lp7463d95dbdr27,lp7463d95dbdr21],[1,1]⟩,⟨[lp7463d95dbdr28,lp7463d95dbdr21],[1,1]⟩,⟨[lp7463d95dbdr27,lp7463d95dbdr29],[1,1]⟩,⟨[lp7463d95dbdr28,lp7463d95dbdr29],[1,1]⟩,⟨[lp7463d95dbdr24,lp7463d95dbdr29],[1,1]⟩,⟨[lp7463d95dbdr27,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr28,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr24,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr24],[1,-1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr24],[1,-1]⟩,⟨[lp7463d95dbdr24,lp7463d95dbdr33],[1,-1]⟩]
private theorem lp7463d95dbdk3:FQ.allOk 3 lp7463d95dbdc3=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc4:List FQ.C:=[⟨[lp7463d95dbdr24,lp7463d95dbdr34],[1,-1]⟩,⟨[lp7463d95dbdr24,lp7463d95dbdr35],[1,-1]⟩,⟨[lp7463d95dbdr24,lp7463d95dbdr36],[1,-1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr33],[1,-1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr33],[1,-1]⟩,⟨[lp7463d95dbdr33,lp7463d95dbdr34],[1,-1]⟩,⟨[lp7463d95dbdr33,lp7463d95dbdr35],[1,-1]⟩,⟨[lp7463d95dbdr33,lp7463d95dbdr36],[1,-1]⟩,⟨[lp7463d95dbdr33,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr34],[1,-1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr34],[1,-1]⟩,⟨[lp7463d95dbdr34,lp7463d95dbdr35],[1,-1]⟩,⟨[lp7463d95dbdr34,lp7463d95dbdr36],[1,-1]⟩,⟨[lp7463d95dbdr34,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr35],[1,-1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr35],[1,-1]⟩]
private theorem lp7463d95dbdk4:FQ.allOk 3 lp7463d95dbdc4=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc5:List FQ.C:=[⟨[lp7463d95dbdr35,lp7463d95dbdr36],[1,-1]⟩,⟨[lp7463d95dbdr35,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr36],[1,-1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr36],[1,-1]⟩,⟨[lp7463d95dbdr36,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr30],[1,1]⟩,⟨[lp7463d95dbdr31,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr32,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr24,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr33,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr34,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr35,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr36,lp7463d95dbdr37],[1,1]⟩,⟨[lp7463d95dbdr22,lp7463d95dbdr23],[-1,1]⟩,⟨[lp7463d95dbdr21,lp7463d95dbdr23],[1,1]⟩]
private theorem lp7463d95dbdk5:FQ.allOk 3 lp7463d95dbdc5=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc6:List FQ.C:=[⟨[lp7463d95dbdr38,lp7463d95dbdr8,lp7463d95dbdr39,lp7463d95dbdr40],[2,1,3,1]⟩,⟨[lp7463d95dbdr22,lp7463d95dbdr41],[-1,1]⟩,⟨[lp7463d95dbdr22,lp7463d95dbdr42],[-1,1]⟩,⟨[lp7463d95dbdr43,lp7463d95dbdr26],[1,1]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr44,lp7463d95dbdr45,lp7463d95dbdr46],[-1,12,4,4]⟩]
private theorem lp7463d95dbdk6:FQ.allOk 3 lp7463d95dbdc6=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc7:List FQ.C:=[⟨[lp7463d95dbdr47,lp7463d95dbdr48,lp7463d95dbdr49,lp7463d95dbdr50,lp7463d95dbdr51,lp7463d95dbdr52],[2,6,-6,1,12,10]⟩,⟨[lp7463d95dbdr47,lp7463d95dbdr53,lp7463d95dbdr49,lp7463d95dbdr51,lp7463d95dbdr54,lp7463d95dbdr50],[2,-1,-1,2,5,1]⟩,⟨[lp7463d95dbdr55,lp7463d95dbdr56,lp7463d95dbdr57,lp7463d95dbdr58,lp7463d95dbdr59,lp7463d95dbdr60],[8,-4,4,4,8,1]⟩,⟨[lp7463d95dbdr61,lp7463d95dbdr62,lp7463d95dbdr58,lp7463d95dbdr63,lp7463d95dbdr64,lp7463d95dbdr65],[-1,1,2,1,4,-2]⟩,⟨[lp7463d95dbdr47,lp7463d95dbdr66,lp7463d95dbdr67,lp7463d95dbdr49,lp7463d95dbdr68,lp7463d95dbdr69],[2,1,10,-6,6,12]⟩,⟨[lp7463d95dbdr70,lp7463d95dbdr71,lp7463d95dbdr72,lp7463d95dbdr73,lp7463d95dbdr74],[4,4,4,-4,1]⟩,⟨[lp7463d95dbdr18,lp7463d95dbdr75,lp7463d95dbdr76,lp7463d95dbdr77,lp7463d95dbdr78,lp7463d95dbdr79],[-12,-6,-6,10,2,1]⟩]
private theorem lp7463d95dbdk7:FQ.allOk 5 lp7463d95dbdc7=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc8:List FQ.C:=[⟨[lp7463d95dbdr80,lp7463d95dbdr58,lp7463d95dbdr81,lp7463d95dbdr82,lp7463d95dbdr83],[4,4,4,4,1]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr85,lp7463d95dbdr86,lp7463d95dbdr87,lp7463d95dbdr88],[4,4,4,4,1]⟩,⟨[lp7463d95dbdr3,lp7463d95dbdr89,lp7463d95dbdr90,lp7463d95dbdr91,lp7463d95dbdr92,lp7463d95dbdr58,lp7463d95dbdr93],[12,16,4,12,4,4,-1]⟩,⟨[lp7463d95dbdr94,lp7463d95dbdr95,lp7463d95dbdr89,lp7463d95dbdr96,lp7463d95dbdr97,lp7463d95dbdr98,lp7463d95dbdr99],[12,12,28,4,4,4,-1]⟩,⟨[lp7463d95dbdr61,lp7463d95dbdr100,lp7463d95dbdr101,lp7463d95dbdr102,lp7463d95dbdr103,lp7463d95dbdr104,lp7463d95dbdr105],[-6,-6,2,10,12,10,1]⟩,⟨[lp7463d95dbdr106,lp7463d95dbdr107,lp7463d95dbdr10,lp7463d95dbdr108,lp7463d95dbdr109,lp7463d95dbdr110,lp7463d95dbdr111],[8,-4,8,4,8,4,1]⟩,⟨[lp7463d95dbdr106,lp7463d95dbdr100,lp7463d95dbdr112,lp7463d95dbdr113,lp7463d95dbdr10,lp7463d95dbdr69,lp7463d95dbdr114],[10,-6,-6,2,10,12,1]⟩,⟨[lp7463d95dbdr115,lp7463d95dbdr116,lp7463d95dbdr96,lp7463d95dbdr117,lp7463d95dbdr118,lp7463d95dbdr119,lp7463d95dbdr58],[5,3,3,6,-4,1,3]⟩,⟨[lp7463d95dbdr120,lp7463d95dbdr121,lp7463d95dbdr122,lp7463d95dbdr39,lp7463d95dbdr123,lp7463d95dbdr49],[1,1,-3,2,1,1]⟩,⟨[lp7463d95dbdr73,lp7463d95dbdr124,lp7463d95dbdr125,lp7463d95dbdr126,lp7463d95dbdr122],[-5,1,1,1,1]⟩,⟨[lp7463d95dbdr127,lp7463d95dbdr128,lp7463d95dbdr75,lp7463d95dbdr129,lp7463d95dbdr130],[1,1,-5,1,1]⟩,⟨[lp7463d95dbdr115,lp7463d95dbdr116,lp7463d95dbdr131,lp7463d95dbdr132,lp7463d95dbdr133,lp7463d95dbdr134,lp7463d95dbdr58],[5,3,6,3,1,-4,3]⟩,⟨[lp7463d95dbdr20,lp7463d95dbdr135,lp7463d95dbdr136,lp7463d95dbdr137,lp7463d95dbdr123,lp7463d95dbdr132,lp7463d95dbdr138],[-1,12,4,4,4,16,12]⟩,⟨[lp7463d95dbdr94,lp7463d95dbdr139,lp7463d95dbdr140,lp7463d95dbdr141,lp7463d95dbdr123,lp7463d95dbdr89,lp7463d95dbdr142],[12,-1,12,4,4,28,4]⟩,⟨[lp7463d95dbdr143,lp7463d95dbdr107,lp7463d95dbdr122,lp7463d95dbdr10,lp7463d95dbdr144,lp7463d95dbdr145,lp7463d95dbdr146],[10,-6,-6,10,-12,2,1]⟩,⟨[lp7463d95dbdr94,lp7463d95dbdr89,lp7463d95dbdr58,lp7463d95dbdr147,lp7463d95dbdr148,lp7463d95dbdr149,lp7463d95dbdr150],[12,28,4,12,4,4,1]⟩]
private theorem lp7463d95dbdk8:FQ.allOk 6 lp7463d95dbdc8=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc9:List FQ.C:=[⟨[lp7463d95dbdr84,lp7463d95dbdr151,lp7463d95dbdr152,lp7463d95dbdr58,lp7463d95dbdr153,lp7463d95dbdr154,lp7463d95dbdr155,lp7463d95dbdr156],[14,2,2,2,2,6,4,1]⟩,⟨[lp7463d95dbdr73,lp7463d95dbdr10,lp7463d95dbdr157,lp7463d95dbdr158,lp7463d95dbdr159,lp7463d95dbdr160,lp7463d95dbdr161,lp7463d95dbdr118],[-5,3,1,1,3,-1,-1,-2]⟩,⟨[lp7463d95dbdr162,lp7463d95dbdr163,lp7463d95dbdr122,lp7463d95dbdr164,lp7463d95dbdr49,lp7463d95dbdr10,lp7463d95dbdr165,lp7463d95dbdr166],[3,1,-1,-1,-5,3,-2,1]⟩,⟨[lp7463d95dbdr151,lp7463d95dbdr84,lp7463d95dbdr167,lp7463d95dbdr58,lp7463d95dbdr135,lp7463d95dbdr168,lp7463d95dbdr169,lp7463d95dbdr170],[4,28,4,4,12,12,12,-1]⟩,⟨[lp7463d95dbdr171,lp7463d95dbdr172,lp7463d95dbdr96,lp7463d95dbdr173,lp7463d95dbdr174,lp7463d95dbdr175,lp7463d95dbdr176,lp7463d95dbdr123],[1,3,5,-1,9,-6,1,3]⟩]
private theorem lp7463d95dbdk9:FQ.allOk 7 lp7463d95dbdc9=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc10:List FQ.C:=[⟨[lp7463d95dbdr177,lp7463d95dbdr178,lp7463d95dbdr132,lp7463d95dbdr179,lp7463d95dbdr180,lp7463d95dbdr181,lp7463d95dbdr96,lp7463d95dbdr182,lp7463d95dbdr51],[5,-1,2,6,14,2,1,1,2]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr183,lp7463d95dbdr184,lp7463d95dbdr132,lp7463d95dbdr185,lp7463d95dbdr123,lp7463d95dbdr186,lp7463d95dbdr187,lp7463d95dbdr188],[14,5,6,1,2,2,1,-1,2]⟩,⟨[lp7463d95dbdr151,lp7463d95dbdr189,lp7463d95dbdr84,lp7463d95dbdr180,lp7463d95dbdr58,lp7463d95dbdr190,lp7463d95dbdr191,lp7463d95dbdr155,lp7463d95dbdr192],[2,-6,14,6,2,12,10,6,1]⟩,⟨[lp7463d95dbdr151,lp7463d95dbdr58,lp7463d95dbdr155,lp7463d95dbdr193,lp7463d95dbdr194,lp7463d95dbdr195,lp7463d95dbdr84,lp7463d95dbdr196,lp7463d95dbdr192],[2,2,6,1,-1,2,14,5,1]⟩,⟨[lp7463d95dbdr151,lp7463d95dbdr197,lp7463d95dbdr180,lp7463d95dbdr155,lp7463d95dbdr58,lp7463d95dbdr198,lp7463d95dbdr199,lp7463d95dbdr84,lp7463d95dbdr188],[2,1,6,6,2,10,6,14,12]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr155,lp7463d95dbdr200,lp7463d95dbdr123,lp7463d95dbdr201,lp7463d95dbdr202,lp7463d95dbdr203,lp7463d95dbdr204,lp7463d95dbdr165],[14,6,1,6,10,-6,2,2,-12]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr205,lp7463d95dbdr206,lp7463d95dbdr207,lp7463d95dbdr208,lp7463d95dbdr123,lp7463d95dbdr209,lp7463d95dbdr77,lp7463d95dbdr203],[6,-12,1,2,-6,14,6,10,2]⟩]
private theorem lp7463d95dbdk10:FQ.allOk 8 lp7463d95dbdc10=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc11:List FQ.C:=[⟨[lp7463d95dbdr210,lp7463d95dbdr107,lp7463d95dbdr179,lp7463d95dbdr180,lp7463d95dbdr132,lp7463d95dbdr211,lp7463d95dbdr203,lp7463d95dbdr10,lp7463d95dbdr109,lp7463d95dbdr212],[10,-6,6,14,6,2,2,10,12,1]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr53,lp7463d95dbdr213,lp7463d95dbdr96,lp7463d95dbdr214,lp7463d95dbdr215,lp7463d95dbdr51,lp7463d95dbdr216,lp7463d95dbdr203,lp7463d95dbdr217],[14,-6,6,6,6,2,12,16,2,1]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr53,lp7463d95dbdr104,lp7463d95dbdr218,lp7463d95dbdr219,lp7463d95dbdr203,lp7463d95dbdr215,lp7463d95dbdr51,lp7463d95dbdr220,lp7463d95dbdr217],[14,-6,10,6,6,2,2,12,10,1]⟩,⟨[lp7463d95dbdr84,lp7463d95dbdr53,lp7463d95dbdr221,lp7463d95dbdr222,lp7463d95dbdr180,lp7463d95dbdr223,lp7463d95dbdr51,lp7463d95dbdr224,lp7463d95dbdr225],[5,-3,2,7,2,3,6,1,1]⟩,⟨[lp7463d95dbdr226,lp7463d95dbdr227,lp7463d95dbdr228,lp7463d95dbdr229,lp7463d95dbdr132,lp7463d95dbdr58,lp7463d95dbdr230,lp7463d95dbdr231,lp7463d95dbdr232,lp7463d95dbdr10],[10,2,1,6,2,14,6,12,-6,10]⟩,⟨[lp7463d95dbdr94,lp7463d95dbdr89,lp7463d95dbdr233,lp7463d95dbdr132,lp7463d95dbdr234,lp7463d95dbdr235,lp7463d95dbdr203,lp7463d95dbdr195,lp7463d95dbdr236,lp7463d95dbdr237],[6,14,10,6,-6,10,2,12,2,1]⟩,⟨[lp7463d95dbdr151,lp7463d95dbdr189,lp7463d95dbdr238,lp7463d95dbdr239,lp7463d95dbdr155,lp7463d95dbdr58,lp7463d95dbdr190,lp7463d95dbdr222,lp7463d95dbdr84,lp7463d95dbdr240],[2,-6,10,6,6,2,12,10,14,1]⟩,⟨[lp7463d95dbdr94,lp7463d95dbdr89,lp7463d95dbdr90,lp7463d95dbdr241,lp7463d95dbdr242,lp7463d95dbdr243,lp7463d95dbdr58,lp7463d95dbdr244,lp7463d95dbdr245,lp7463d95dbdr246],[6,14,2,10,-6,6,2,-12,10,1]⟩,⟨[lp7463d95dbdr127,lp7463d95dbdr247,lp7463d95dbdr203,lp7463d95dbdr123,lp7463d95dbdr89,lp7463d95dbdr248,lp7463d95dbdr249,lp7463d95dbdr250,lp7463d95dbdr251,lp7463d95dbdr252],[6,-6,2,6,14,2,-12,6,16,1]⟩,⟨[lp7463d95dbdr61,lp7463d95dbdr132,lp7463d95dbdr123,lp7463d95dbdr253,lp7463d95dbdr254,lp7463d95dbdr255,lp7463d95dbdr256,lp7463d95dbdr257,lp7463d95dbdr58,lp7463d95dbdr205],[-6,8,4,8,2,8,1,10,4,-12]⟩]
private theorem lp7463d95dbdk11:FQ.allOk 9 lp7463d95dbdc11=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc12:List FQ.C:=[⟨[lp7463d95dbdr258,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr123,lp7463d95dbdr262,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr265,lp7463d95dbdr266],[1,-1800908220,2495732048,865276752,157869042,865276752,134703474,105031525,68781715,29457446,22450579]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr265,lp7463d95dbdr267,lp7463d95dbdr268],[1,-1800908220,2495732048,865276752,157869042,865276752,105031525,68781715,29457446,22450579,134703474]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr123,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr271,lp7463d95dbdr272,lp7463d95dbdr273],[1,2495732048,157869042,865276752,865276752,134703474,105031525,68781715,29457446,22450579,-450227055]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr268,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr271,lp7463d95dbdr267,lp7463d95dbdr273],[1,134703474,2495732048,157869042,865276752,865276752,105031525,68781715,29457446,22450579,-450227055]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr123,lp7463d95dbdr243,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr274,lp7463d95dbdr267,lp7463d95dbdr275],[1,865276752,157869042,2495732048,865276752,134703474,105031525,68781715,29457446,22450579,-450227055]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr123,lp7463d95dbdr243,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr276,lp7463d95dbdr267,lp7463d95dbdr277],[1,865276752,157869042,2495732048,865276752,134703474,105031525,68781715,29457446,22450579,450227055]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr278,lp7463d95dbdr279,lp7463d95dbdr243,lp7463d95dbdr280,lp7463d95dbdr281,lp7463d95dbdr282,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr285],[1,3361008800,1630455296,157869042,3461107008,865276752,2495732048,134703474,105031525,68781715,29457446,22450579,85333619]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr286,lp7463d95dbdr287,lp7463d95dbdr288,lp7463d95dbdr289,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr58,lp7463d95dbdr135,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr290],[3,2595830256,5856740848,10083026400,8452571104,473607126,5856740848,13343936992,10083026400,404110422,315094575,206345145,88372338,67351737,-1208184355]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr278,lp7463d95dbdr243,lp7463d95dbdr280,lp7463d95dbdr286,lp7463d95dbdr291,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr285],[1,2495732048,2495732048,865276752,157869042,6722017600,865276752,2495732048,134703474,105031525,68781715,29457446,22450579,85333619]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr278,lp7463d95dbdr282,lp7463d95dbdr243,lp7463d95dbdr280,lp7463d95dbdr281,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr279,lp7463d95dbdr285],[1,3361008800,2495732048,157869042,3461107008,865276752,134703474,105031525,68781715,29457446,22450579,1630455296,85333619]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr58,lp7463d95dbdr287,lp7463d95dbdr288,lp7463d95dbdr289,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr135,lp7463d95dbdr286,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr290],[3,13343936992,5856740848,10083026400,8452571104,473607126,5856740848,10083026400,2595830256,404110422,315094575,206345145,88372338,67351737,-1208184355]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr84,lp7463d95dbdr278,lp7463d95dbdr243,lp7463d95dbdr291,lp7463d95dbdr280,lp7463d95dbdr286,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr288,lp7463d95dbdr285],[1,4991464096,865276752,157869042,2495732048,4226285552,865276752,134703474,105031525,68781715,29457446,22450579,2495732048,85333619]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr245,lp7463d95dbdr278,lp7463d95dbdr243,lp7463d95dbdr292,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr104,lp7463d95dbdr285],[1,2495732048,865276752,157869042,2495732048,6722017600,134703474,105031525,68781715,29457446,22450579,865276752,85333619]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr203,lp7463d95dbdr287,lp7463d95dbdr288,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr293,lp7463d95dbdr100,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr285],[1,2545781152,1680504400,3361008800,815227648,157869042,1680504400,865276752,-4226285552,134703474,105031525,68781715,29457446,22450579,301652807]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr279,lp7463d95dbdr288,lp7463d95dbdr294,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr293,lp7463d95dbdr100,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr285],[1,2495732048,3361008800,865276752,3361008800,157869042,865276752,-3361008800,134703474,105031525,68781715,29457446,22450579,301652807]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr268,lp7463d95dbdr287,lp7463d95dbdr278,lp7463d95dbdr280,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr286,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr267,lp7463d95dbdr245,lp7463d95dbdr290],[3,404110422,2495732048,5091562304,10183124608,473607126,2495732048,2595830256,315094575,206345145,88372338,67351737,4991464096,-367932155]⟩]
private theorem lp7463d95dbdk12:FQ.allOk 14 lp7463d95dbdc12=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc13:List FQ.C:=[⟨[lp7463d95dbdr258,lp7463d95dbdr268,lp7463d95dbdr245,lp7463d95dbdr278,lp7463d95dbdr243,lp7463d95dbdr292,lp7463d95dbdr280,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr267,lp7463d95dbdr104,lp7463d95dbdr285],[1,134703474,2495732048,865276752,157869042,2495732048,6722017600,105031525,68781715,29457446,22450579,865276752,85333619]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr268,lp7463d95dbdr279,lp7463d95dbdr288,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr293,lp7463d95dbdr295,lp7463d95dbdr100,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr267,lp7463d95dbdr285],[1,134703474,2495732048,3361008800,2495732048,157869042,865276752,865276752,-2495732048,105031525,68781715,29457446,22450579,301652807]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr288,lp7463d95dbdr295,lp7463d95dbdr243,lp7463d95dbdr84,lp7463d95dbdr279,lp7463d95dbdr281,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr296,lp7463d95dbdr293,lp7463d95dbdr297],[3,10083026400,2595830256,473607126,7487196144,4991464096,2495732048,404110422,315094575,206345145,88372338,67351737,100098208,904958421]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr265,lp7463d95dbdr266],[1,-1451261700,2289481344,856848736,56720072,6443684003840,856848736,98322815,30634288,39368898,11924382]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr265,lp7463d95dbdr299],[1,-1451261700,2289481344,856848736,56720072,6443684003840,856848736,98322815,30634288,39368898,11924382]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr300,lp7463d95dbdr266],[1,-1451261700,2289481344,856848736,56720072,6443684003840,856848736,98322815,30634288,39368898,11924382]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr300,lp7463d95dbdr299],[1,-1451261700,2289481344,856848736,56720072,6443684003840,856848736,98322815,30634288,39368898,11924382]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr301,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr273],[1,2289481344,56720072,856848736,6443684003840,856848736,98322815,30634288,39368898,11924382,-362815425]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr301,lp7463d95dbdr302,lp7463d95dbdr299,lp7463d95dbdr273],[1,2289481344,56720072,856848736,6443684003840,856848736,98322815,30634288,39368898,11924382,-362815425]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr301,lp7463d95dbdr300,lp7463d95dbdr303,lp7463d95dbdr273],[1,2289481344,56720072,856848736,6443684003840,856848736,98322815,30634288,39368898,11924382,-362815425]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr301,lp7463d95dbdr300,lp7463d95dbdr299,lp7463d95dbdr273],[1,2289481344,56720072,856848736,6443684003840,856848736,98322815,30634288,39368898,11924382,-362815425]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr260,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr304,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr275],[1,856848736,56720072,2289481344,6443684003840,856848736,98322815,30634288,39368898,11924382,-362815425]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr260,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr306,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr277],[1,856848736,56720072,2289481344,6443684003840,856848736,98322815,30634288,39368898,11924382,362815425]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr287,lp7463d95dbdr279,lp7463d95dbdr295,lp7463d95dbdr288,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr308,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr285],[1,716316304,140532432,1573165040,3146330080,56720072,716316304,1573165040,6443255579472,428424368,98322815,30634288,39368898,11924382,331864231]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr287,lp7463d95dbdr279,lp7463d95dbdr295,lp7463d95dbdr288,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr308,lp7463d95dbdr309,lp7463d95dbdr299,lp7463d95dbdr285],[1,716316304,140532432,1573165040,3146330080,56720072,716316304,1573165040,6443255579472,428424368,98322815,30634288,39368898,11924382,331864231]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr287,lp7463d95dbdr279,lp7463d95dbdr295,lp7463d95dbdr288,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr308,lp7463d95dbdr300,lp7463d95dbdr272,lp7463d95dbdr285],[1,716316304,140532432,1573165040,3146330080,56720072,716316304,1573165040,6443255579472,428424368,98322815,30634288,39368898,11924382,331864231]⟩]
private theorem lp7463d95dbdk13:FQ.allOk 14 lp7463d95dbdc13=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc14:List FQ.C:=[⟨[lp7463d95dbdr298,lp7463d95dbdr287,lp7463d95dbdr279,lp7463d95dbdr295,lp7463d95dbdr288,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr308,lp7463d95dbdr300,lp7463d95dbdr299,lp7463d95dbdr285],[1,716316304,140532432,1573165040,3146330080,56720072,716316304,1573165040,6443255579472,428424368,98322815,30634288,39368898,11924382,331864231]⟩,⟨[lp7463d95dbdr298,lp7463d95dbdr288,lp7463d95dbdr295,lp7463d95dbdr245,lp7463d95dbdr243,lp7463d95dbdr84,lp7463d95dbdr279,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr308,lp7463d95dbdr310,lp7463d95dbdr311,lp7463d95dbdr297],[1,1713697472,856848736,1432632608,56720072,856848736,2289481344,6443255579472,428424368,98322815,30634288,39368898,11924382,292495333]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr265,lp7463d95dbdr266],[1,-164655944,256862656,48636064,12922858,625661378560,48636064,5533356,10827372,2674198,1639547]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr259,lp7463d95dbdr260,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr265,lp7463d95dbdr299],[1,-164655944,256862656,48636064,12922858,625661378560,48636064,5533356,10827372,2674198,1639547]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr271,lp7463d95dbdr303,lp7463d95dbdr273],[1,256862656,12922858,48636064,625661378560,48636064,5533356,10827372,2674198,1639547,-41163986]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr260,lp7463d95dbdr243,lp7463d95dbdr261,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr271,lp7463d95dbdr299,lp7463d95dbdr273],[1,256862656,12922858,48636064,625661378560,48636064,5533356,10827372,2674198,1639547,-41163986]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr260,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr274,lp7463d95dbdr303,lp7463d95dbdr275],[1,48636064,12922858,256862656,625661378560,48636064,5533356,10827372,2674198,1639547,-41163986]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr261,lp7463d95dbdr243,lp7463d95dbdr260,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr276,lp7463d95dbdr303,lp7463d95dbdr277],[1,48636064,12922858,256862656,625661378560,48636064,5533356,10827372,2674198,1639547,41163986]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr287,lp7463d95dbdr279,lp7463d95dbdr278,lp7463d95dbdr288,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr303,lp7463d95dbdr285],[3,159590528,291816384,305498720,610997440,38768574,159590528,610997440,1876911181584,72954096,16600068,32482116,8022594,4918641,5189620]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr287,lp7463d95dbdr245,lp7463d95dbdr295,lp7463d95dbdr288,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr285,lp7463d95dbdr313],[3,256862656,110954464,402770848,805541696,38768574,256862656,402770848,1876911181584,72954096,16600068,32482116,8022594,81564300,4918641]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr245,lp7463d95dbdr278,lp7463d95dbdr280,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr314,lp7463d95dbdr287,lp7463d95dbdr281,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr299,lp7463d95dbdr290],[1,187453792,118044928,333361984,12922858,69408864,625661378560,69408864,48636064,5533356,10827372,2674198,1639547,-2323132]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr282,lp7463d95dbdr278,lp7463d95dbdr280,lp7463d95dbdr243,lp7463d95dbdr315,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr299,lp7463d95dbdr285],[1,256862656,305498720,610997440,12922858,256862656,625637060528,24318032,5533356,10827372,2674198,1639547,15029084]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr278,lp7463d95dbdr282,lp7463d95dbdr243,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr279,lp7463d95dbdr299,lp7463d95dbdr285],[1,305498720,256862656,12922858,97272128,625637060528,24318032,5533356,10827372,2674198,256862656,1639547,15029084]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr287,lp7463d95dbdr253,lp7463d95dbdr289,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr280,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr299,lp7463d95dbdr290],[3,256862656,916496160,402770848,38768574,256862656,1876911181584,72954096,805541696,16600068,32482116,8022594,4918641,-19128412]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr278,lp7463d95dbdr243,lp7463d95dbdr291,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr84,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr288,lp7463d95dbdr299,lp7463d95dbdr285],[1,48636064,12922858,256862656,354134784,625637060528,24318032,513725312,5533356,10827372,2674198,256862656,1639547,15029084]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr279,lp7463d95dbdr316,lp7463d95dbdr243,lp7463d95dbdr100,lp7463d95dbdr317,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr203,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr299,lp7463d95dbdr285],[1,305498720,305498720,12922858,-48636064,48636064,625637060528,24318032,48636064,5533356,10827372,2674198,1639547,27188100]⟩]
private theorem lp7463d95dbdk14:FQ.allOk 14 lp7463d95dbdc14=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc15:List FQ.C:=[⟨[lp7463d95dbdr312,lp7463d95dbdr307,lp7463d95dbdr318,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr319,lp7463d95dbdr100,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr299,lp7463d95dbdr290],[1,24318032,305498720,256862656,12922858,256862656,610997440,625637060528,5533356,10827372,2674198,1639547,-49186580]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr288,lp7463d95dbdr295,lp7463d95dbdr245,lp7463d95dbdr243,lp7463d95dbdr84,lp7463d95dbdr279,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr320,lp7463d95dbdr297],[1,97272128,48636064,208226592,12922858,48636064,256862656,625637060528,24318032,5533356,10827372,2674198,1639547,27188100]⟩]
private theorem lp7463d95dbdk15:FQ.allOk 14 lp7463d95dbdc15=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc16:List FQ.C:=[⟨[lp7463d95dbdr258,lp7463d95dbdr245,lp7463d95dbdr321,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr322,lp7463d95dbdr287,lp7463d95dbdr286,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr280,lp7463d95dbdr285],[3,10083026400,10183124608,473607126,2495732048,5091562304,2495732048,2595830256,404110422,315094575,206345145,88372338,67351737,10183124608,2177848997]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr321,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr322,lp7463d95dbdr286,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr280,lp7463d95dbdr285],[3,10183124608,10083026400,2495732048,473607126,2495732048,5091562304,2595830256,404110422,315094575,206345145,88372338,67351737,10183124608,2177848997]⟩,⟨[lp7463d95dbdr258,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr321,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr322,lp7463d95dbdr286,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr280,lp7463d95dbdr285],[3,10083026400,2495732048,10183124608,473607126,2495732048,5091562304,2595830256,404110422,315094575,206345145,88372338,67351737,10183124608,2177848997]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr315,lp7463d95dbdr324,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr317,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr325,lp7463d95dbdr326,lp7463d95dbdr293,lp7463d95dbdr268],[1,1471728620,1206611228,413837120,3284791716,341334476,157869042,341334476,4491402944,134703474,105031525,68781715,29457446,22450579,865276752,1184875512]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr327,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr324,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr325,lp7463d95dbdr328,lp7463d95dbdr268],[3,2495732048,367932155,1241511360,2495732048,7587294352,473607126,2495732048,5091562304,2595830256,404110422,315094575,206345145,88372338,67351737,6498083776]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr324,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr329,lp7463d95dbdr328,lp7463d95dbdr268],[3,2495732048,-102815141,7587294352,2495732048,473607126,2495732048,1241511360,5091562304,2595830256,404110422,315094575,206345145,88372338,67351737,6498083776]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr330,lp7463d95dbdr245,lp7463d95dbdr89,lp7463d95dbdr331,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr329,lp7463d95dbdr328,lp7463d95dbdr332],[3,2495732048,-102815141,7587294352,7587294352,5091562304,1241511360,2495732048,473607126,2595830256,404110422,315094575,206345145,88372338,67351737,1880128598]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr324,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr268,lp7463d95dbdr317,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr334],[3,2495732048,5091562304,1241511360,2495732048,473607126,2495732048,6498083776,7587294352,2595830256,404110422,315094575,206345145,88372338,67351737,367932155]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr331,lp7463d95dbdr287,lp7463d95dbdr280,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr336,lp7463d95dbdr337,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr104,lp7463d95dbdr334],[1,157869042,280127856,3946157696,1070477902,693964976,413837120,1559241728,134703474,105031525,68781715,29457446,22450579,865276752,191616905]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr245,lp7463d95dbdr331,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr287,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr339,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr334],[3,3737243408,473607126,7587294352,7587294352,2495732048,3211433706,2495732048,5091562304,2595830256,404110422,315094575,206345145,88372338,67351737,367932155]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr330,lp7463d95dbdr89,lp7463d95dbdr331,lp7463d95dbdr84,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr277],[1,1674927448,205201150,5035936248,5244572218,1070477902,205201150,157869042,6710863696,865276752,134703474,105031525,68781715,29457446,22450579,435998818]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr330,lp7463d95dbdr89,lp7463d95dbdr331,lp7463d95dbdr293,lp7463d95dbdr84,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr341],[1,1674927448,205201150,5035936248,5244572218,1070477902,205201150,157869042,865276752,6710863696,134703474,105031525,68781715,29457446,22450579,347626480]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr330,lp7463d95dbdr89,lp7463d95dbdr293,lp7463d95dbdr331,lp7463d95dbdr84,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr329,lp7463d95dbdr328,lp7463d95dbdr342],[1,1674927448,205201150,5035936248,5244572218,1070477902,205201150,865276752,157869042,6710863696,134703474,105031525,68781715,29457446,22450579,347626480]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr338,lp7463d95dbdr343,lp7463d95dbdr344,lp7463d95dbdr280,lp7463d95dbdr335,lp7463d95dbdr281,lp7463d95dbdr345,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr331,lp7463d95dbdr347,lp7463d95dbdr348,lp7463d95dbdr132,lp7463d95dbdr349],[1,227008094,347411914,640845214,6495009506,1070477902,411260564,227008094,134703474,68781715,157869042,105031525,29457446,344835358,22450579]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr350,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr331,lp7463d95dbdr347,lp7463d95dbdr348,lp7463d95dbdr351,lp7463d95dbdr245,lp7463d95dbdr349],[3,5091562304,7587294352,7587294352,3211433706,2495732048,2495732048,2595830256,404110422,206345145,473607126,315094575,88372338,-411260564,3737243408,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr38,lp7463d95dbdr352,lp7463d95dbdr331,lp7463d95dbdr335,lp7463d95dbdr317,lp7463d95dbdr97,lp7463d95dbdr286,lp7463d95dbdr353,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr354,lp7463d95dbdr355],[1,9217749648,2495732048,157869042,1070477902,6722017600,451439632,865276752,413837120,134703474,105031525,68781715,29457446,22450579,173705957]⟩]
private theorem lp7463d95dbdk16:FQ.allOk 15 lp7463d95dbdc16=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc17:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr338,lp7463d95dbdr58,lp7463d95dbdr356,lp7463d95dbdr89,lp7463d95dbdr335,lp7463d95dbdr287,lp7463d95dbdr331,lp7463d95dbdr357,lp7463d95dbdr286,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr359],[1,1925025472,1097351232,1925025472,1473585840,1070477902,1473585840,157869042,2338862592,865276752,134703474,105031525,68781715,29457446,22450579,-194690503]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr359,lp7463d95dbdr287,lp7463d95dbdr360,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr331,lp7463d95dbdr357,lp7463d95dbdr286,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr299,lp7463d95dbdr358],[3,-102815141,2495732048,3850050944,3211433706,2495732048,10183124608,473607126,1241511360,2595830256,404110422,315094575,206345145,88372338,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr361,lp7463d95dbdr287,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr338,lp7463d95dbdr331,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr359],[3,5091562304,2495732048,7587294352,3737243408,3211433706,2495732048,3850050944,473607126,2595830256,404110422,315094575,206345145,88372338,67351737,-102815141]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr338,lp7463d95dbdr335,lp7463d95dbdr331,lp7463d95dbdr362,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr363,lp7463d95dbdr328,lp7463d95dbdr364,lp7463d95dbdr342],[3,3925990928,3537046992,3925990928,6472344298,473607126,3411057904,2595830256,404110422,315094575,206345145,88372338,67351737,815227648,1350681165]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr365,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr338,lp7463d95dbdr335,lp7463d95dbdr331,lp7463d95dbdr362,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr329,lp7463d95dbdr328,lp7463d95dbdr364],[3,1350681165,3537046992,3925990928,3925990928,6472344298,473607126,3411057904,2595830256,404110422,315094575,206345145,88372338,67351737,815227648]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr84,lp7463d95dbdr367,lp7463d95dbdr245,lp7463d95dbdr315,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr317,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr368,lp7463d95dbdr369,lp7463d95dbdr370,lp7463d95dbdr371],[1,3870148444,1169981332,618368736,1350083556,313132596,56720072,313132596,5040129776,6443255579472,428424368,98322815,30634288,39368898,11924382,1387051896]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr327,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr367,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr368,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr371],[1,763160448,73138065,618368736,1620009184,3240018368,56720072,763160448,1620009184,6443255579472,428424368,98322815,30634288,39368898,11924382,2287107600]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr367,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr276,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr371],[1,763160448,18764799,3240018368,1620009184,56720072,763160448,618368736,1620009184,6443255579472,428424368,98322815,30634288,39368898,11924382,2287107600]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr367,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr371,lp7463d95dbdr317,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr372,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr334],[1,763160448,1620009184,618368736,1620009184,56720072,763160448,2287107600,3240018368,6443255579472,428424368,98322815,30634288,39368898,11924382,73138065]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr374,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr372,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr277],[1,2132113504,39341960,6135292320,6714319096,896190696,39341960,56720072,8267405824,6443255579472,428424368,98322815,30634288,39368898,11924382,435047309]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr307,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr84,lp7463d95dbdr283,lp7463d95dbdr271,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr341],[1,2132113504,39341960,6135292320,6714319096,896190696,39341960,428424368,56720072,6443255579472,8267405824,98322815,30634288,39368898,11924382,343144445]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr262,lp7463d95dbdr374,lp7463d95dbdr84,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr276,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr342],[1,2132113504,39341960,6135292320,6714319096,896190696,39341960,6443255579472,56720072,8267405824,428424368,98322815,30634288,39368898,11924382,343144445]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr344,lp7463d95dbdr280,lp7463d95dbdr351,lp7463d95dbdr375,lp7463d95dbdr315,lp7463d95dbdr376,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr379],[1,618368736,5815700160,838219644,896190696,2289481344,238480000,6443255579472,428424368,11924382,56720072,39368898,98322815,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr350,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr351,lp7463d95dbdr245,lp7463d95dbdr379],[1,1620009184,3240018368,3240018368,896190696,763160448,763160448,6443255579472,428424368,11924382,56720072,39368898,98322815,75059196,2238377920,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr380,lp7463d95dbdr180,lp7463d95dbdr355,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr287,lp7463d95dbdr358,lp7463d95dbdr374],[1,1620009184,1001640448,18764799,896190696,763160448,3240018368,6443255579472,428424368,98322815,30634288,39368898,763160448,11924382,56720072]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr338,lp7463d95dbdr58,lp7463d95dbdr356,lp7463d95dbdr89,lp7463d95dbdr375,lp7463d95dbdr287,lp7463d95dbdr374,lp7463d95dbdr357,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr300,lp7463d95dbdr299,lp7463d95dbdr354,lp7463d95dbdr359],[1,1502460672,265723200,1502460672,1263980672,896190696,1263980672,56720072,2120829408,6443255579472,428424368,98322815,30634288,39368898,11924382,-106440257]⟩]
private theorem lp7463d95dbdk17:FQ.allOk 15 lp7463d95dbdc17=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc18:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr360,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr374,lp7463d95dbdr357,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr300,lp7463d95dbdr299,lp7463d95dbdr354,lp7463d95dbdr359],[1,763160448,1001640448,896190696,763160448,3240018368,56720072,618368736,6443255579472,428424368,98322815,30634288,39368898,11924382,18764799]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr361,lp7463d95dbdr287,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr338,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr300,lp7463d95dbdr299,lp7463d95dbdr354,lp7463d95dbdr359],[1,1620009184,763160448,3240018368,2238377920,896190696,763160448,1001640448,56720072,6443255579472,428424368,98322815,30634288,39368898,11924382,18764799]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr365,lp7463d95dbdr245,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr375,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr276,lp7463d95dbdr267,lp7463d95dbdr381,lp7463d95dbdr370],[3,1088446275,422473600,5730530432,5730530432,5553837304,170160216,3286862512,19329766738416,1285273104,294968445,91902864,118106694,716316304,35773146]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr382,lp7463d95dbdr287,lp7463d95dbdr280,lp7463d95dbdr383,lp7463d95dbdr89,lp7463d95dbdr374,lp7463d95dbdr180,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr384],[1,896190696,763160448,3240018368,1620009184,763160448,56720072,1001640448,6443255579472,428424368,98322815,30634288,39368898,11924382,18764799]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr385,lp7463d95dbdr382,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr381,lp7463d95dbdr358],[3,1088446275,5553837304,5730530432,5730530432,422473600,170160216,3286862512,19329766738416,1285273104,294968445,91902864,118106694,716316304,35773146]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr245,lp7463d95dbdr321,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr322,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr280,lp7463d95dbdr299,lp7463d95dbdr285],[3,916496160,805541696,38768574,256862656,402770848,256862656,1876911181584,72954096,16600068,32482116,8022594,805541696,4918641,182257012]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr321,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr322,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr280,lp7463d95dbdr299,lp7463d95dbdr285],[3,805541696,916496160,256862656,38768574,256862656,402770848,1876911181584,72954096,16600068,32482116,8022594,805541696,4918641,182257012]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr287,lp7463d95dbdr288,lp7463d95dbdr321,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr322,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr245,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr84,lp7463d95dbdr299,lp7463d95dbdr285],[3,256862656,805541696,805541696,38768574,256862656,402770848,1876911181584,72954096,110954464,16600068,32482116,8022594,805541696,4918641,182257012]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr84,lp7463d95dbdr367,lp7463d95dbdr245,lp7463d95dbdr315,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr317,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr325,lp7463d95dbdr358,lp7463d95dbdr371],[1,261779696,108752400,24612064,76513648,60116336,12922858,60116336,370532096,625637060528,24318032,5533356,10827372,2674198,1639547,135542384]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr387,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr338,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr329,lp7463d95dbdr358,lp7463d95dbdr374],[3,256862656,4939370,683725714,805541696,195652174,207118674,256862656,121815982,1876911181584,72954096,16600068,32482116,8022594,4918641,38768574]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr373,lp7463d95dbdr245,lp7463d95dbdr89,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr329,lp7463d95dbdr358,lp7463d95dbdr388],[3,256862656,4939370,805541696,805541696,402770848,73836192,256862656,38768574,1876911181584,72954096,16600068,32482116,8022594,4918641,195652174]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr367,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr371,lp7463d95dbdr317,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr334],[3,256862656,402770848,73836192,402770848,38768574,256862656,559654448,805541696,1876911181584,72954096,16600068,32482116,8022594,4918641,19128412]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr374,lp7463d95dbdr287,lp7463d95dbdr280,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr337,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr336,lp7463d95dbdr358,lp7463d95dbdr334],[1,12922858,52804800,301329984,69039558,77416864,126052928,625637060528,24318032,5533356,10827372,2674198,24612064,1639547,10478148]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr287,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr339,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr334],[3,476607040,38768574,805541696,805541696,256862656,207118674,256862656,402770848,1876911181584,72954096,16600068,32482116,8022594,4918641,19128412]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr374,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr277],[1,175248680,20403494,529383464,533592034,69039558,20403494,12922858,704632144,625637060528,24318032,5533356,10827372,2674198,1639547,38984833]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr307,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr84,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr341],[1,175248680,20403494,529383464,533592034,69039558,20403494,24318032,12922858,625637060528,704632144,5533356,10827372,2674198,1639547,30962239]⟩]
private theorem lp7463d95dbdk18:FQ.allOk 15 lp7463d95dbdc18=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc19:List FQ.C:=[⟨[lp7463d95dbdr386,lp7463d95dbdr340,lp7463d95dbdr336,lp7463d95dbdr338,lp7463d95dbdr245,lp7463d95dbdr373,lp7463d95dbdr89,lp7463d95dbdr262,lp7463d95dbdr374,lp7463d95dbdr84,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr329,lp7463d95dbdr358,lp7463d95dbdr342],[1,175248680,20403494,529383464,533592034,69039558,20403494,625637060528,12922858,704632144,24318032,5533356,10827372,2674198,1639547,30962239]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr344,lp7463d95dbdr280,lp7463d95dbdr351,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr374,lp7463d95dbdr348],[3,73836192,147672384,19757480,207118674,256862656,256862656,328934656,1876911181584,72954096,32482116,4918641,16600068,38768574,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr350,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr351,lp7463d95dbdr374,lp7463d95dbdr245,lp7463d95dbdr348],[3,402770848,805541696,805541696,207118674,256862656,256862656,1876911181584,72954096,32482116,4918641,16600068,19757480,38768574,476607040,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr380,lp7463d95dbdr180,lp7463d95dbdr355,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr287,lp7463d95dbdr374,lp7463d95dbdr377],[3,402770848,328934656,4939370,207118674,256862656,805541696,1876911181584,72954096,16600068,32482116,8022594,256862656,38768574,4918641]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr338,lp7463d95dbdr58,lp7463d95dbdr356,lp7463d95dbdr89,lp7463d95dbdr375,lp7463d95dbdr287,lp7463d95dbdr374,lp7463d95dbdr357,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr299,lp7463d95dbdr354,lp7463d95dbdr359],[1,164467328,115243200,164467328,140443328,69039558,140443328,12922858,189079392,625637060528,24318032,5533356,10827372,2674198,1639547,-12059154]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr360,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr374,lp7463d95dbdr357,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr299,lp7463d95dbdr354,lp7463d95dbdr359],[3,256862656,328934656,207118674,256862656,805541696,38768574,73836192,1876911181584,72954096,16600068,32482116,8022594,4918641,4939370]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr361,lp7463d95dbdr287,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr338,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr299,lp7463d95dbdr354,lp7463d95dbdr359],[3,402770848,256862656,805541696,476607040,207118674,256862656,328934656,38768574,1876911181584,72954096,16600068,32482116,8022594,4918641,4939370]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr338,lp7463d95dbdr375,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr363,lp7463d95dbdr381,lp7463d95dbdr358,lp7463d95dbdr342],[1,277635456,232838656,277635456,207857286,12922858,83340496,625637060528,24318032,5533356,10827372,2674198,34704432,1639547,41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr365,lp7463d95dbdr245,lp7463d95dbdr84,lp7463d95dbdr338,lp7463d95dbdr375,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr329,lp7463d95dbdr381,lp7463d95dbdr358],[1,41163986,232838656,277635456,277635456,207857286,12922858,83340496,625637060528,24318032,5533356,10827372,2674198,34704432,1639547]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr390,lp7463d95dbdr287,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr391,lp7463d95dbdr392,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr394],[3,402770848,256862656,73836192,1876911181584,256862656,805541696,207118674,-38768574,72954096,16600068,32482116,8022594,4918641,4939370]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr395,lp7463d95dbdr338,lp7463d95dbdr392,lp7463d95dbdr89,lp7463d95dbdr391,lp7463d95dbdr262,lp7463d95dbdr84,lp7463d95dbdr317,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr287,lp7463d95dbdr358,lp7463d95dbdr394],[3,402770848,328934656,-38768574,256862656,207118674,1876911181584,805541696,476607040,72954096,16600068,32482116,8022594,256862656,4918641,4939370]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr382,lp7463d95dbdr307,lp7463d95dbdr280,lp7463d95dbdr89,lp7463d95dbdr396,lp7463d95dbdr180,lp7463d95dbdr262,lp7463d95dbdr374,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr287,lp7463d95dbdr358,lp7463d95dbdr397],[3,207118674,72954096,805541696,256862656,4939370,328934656,1876911181584,38768574,16600068,32482116,8022594,256862656,4918641,402770848]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr89,lp7463d95dbdr382,lp7463d95dbdr245,lp7463d95dbdr396,lp7463d95dbdr280,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr287,lp7463d95dbdr358,lp7463d95dbdr398],[3,256862656,207118674,73836192,4939370,805541696,38768574,1876911181584,72954096,16600068,32482116,8022594,256862656,4918641,402770848]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr385,lp7463d95dbdr382,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr338,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr381,lp7463d95dbdr358],[1,41163986,207857286,277635456,232838656,277635456,12922858,83340496,625637060528,24318032,5533356,10827372,2674198,34704432,1639547]⟩]
private theorem lp7463d95dbdk19:FQ.allOk 15 lp7463d95dbdc19=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc20:List FQ.C:=[⟨[lp7463d95dbdr258,lp7463d95dbdr287,lp7463d95dbdr399,lp7463d95dbdr278,lp7463d95dbdr280,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr286,lp7463d95dbdr400,lp7463d95dbdr262,lp7463d95dbdr269,lp7463d95dbdr283,lp7463d95dbdr284,lp7463d95dbdr272,lp7463d95dbdr401,lp7463d95dbdr290],[5,2495732048,4991464096,16805044000,23627159808,789345210,2495732048,4991464096,4326383760,4991464096,673517370,525157625,343908575,147287230,112252895,4991464096,-2692996965]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr402,lp7463d95dbdr403,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr317,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr325,lp7463d95dbdr326,lp7463d95dbdr268],[5,235373459,5091562304,2069185600,5856740848,789345210,5856740848,5091562304,5091562304,10948303152,673517370,525157625,343908575,147287230,112252895,4041389888]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr402,lp7463d95dbdr245,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr403,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr325,lp7463d95dbdr328,lp7463d95dbdr268],[5,5856740848,235373459,2069185600,5091562304,789345210,5856740848,5091562304,5091562304,10948303152,673517370,525157625,343908575,147287230,112252895,4041389888]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr245,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr403,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr265,lp7463d95dbdr329,lp7463d95dbdr328,lp7463d95dbdr268],[5,5856740848,677235149,2069185600,5091562304,789345210,5856740848,5091562304,5091562304,10948303152,673517370,525157625,343908575,147287230,112252895,4041389888]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr403,lp7463d95dbdr338,lp7463d95dbdr331,lp7463d95dbdr334,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr387,lp7463d95dbdr336,lp7463d95dbdr404,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr405],[2,1070477902,1070477902,315738084,138851897,1444833114,1876693778,4289931018,1466291478,431860664,576851168,269406948,210063050,137563430,58914892,44901158,493626734]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr406,lp7463d95dbdr287,lp7463d95dbdr404,lp7463d95dbdr407,lp7463d95dbdr317,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr403,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr275],[5,-4830735098,5856740848,5091562304,-789345210,5091562304,5856740848,2069185600,5091562304,10948303152,673517370,525157625,343908575,147287230,112252895,235373459]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr403,lp7463d95dbdr408,lp7463d95dbdr317,lp7463d95dbdr275,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr409],[5,5091562304,263115070,5091562304,235373459,5856740848,5856740848,5091562304,2069185600,10948303152,673517370,525157625,343908575,147287230,112252895,-4567620028]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr404,lp7463d95dbdr275,lp7463d95dbdr245,lp7463d95dbdr410,lp7463d95dbdr403,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr328,lp7463d95dbdr411],[5,5091562304,235373459,2069185600,789345210,5091562304,5856740848,5856740848,5091562304,10948303152,673517370,525157625,343908575,147287230,112252895,4041389888]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr413,lp7463d95dbdr414,lp7463d95dbdr415,lp7463d95dbdr358,lp7463d95dbdr416,lp7463d95dbdr268],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,2230686577,206345145,88372338,67351737,315094575,6498083776]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr417,lp7463d95dbdr415,lp7463d95dbdr354,lp7463d95dbdr418,lp7463d95dbdr419],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,6498083776,2339436007,88372338,67351737,206345145,315094575]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr415,lp7463d95dbdr419,lp7463d95dbdr413,lp7463d95dbdr412,lp7463d95dbdr421],[3,2495732048,-411260564,7587294352,2495732048,206345145,473607126,2495732048,1241511360,2595830256,404110422,6498083776,88372338,315094575,2545781152,2545781152,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr415,lp7463d95dbdr347,lp7463d95dbdr413,lp7463d95dbdr412,lp7463d95dbdr349],[3,2495732048,-411260564,7587294352,2495732048,473607126,2495732048,1241511360,2595830256,404110422,206345145,6498083776,88372338,315094575,2545781152,2545781152,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr265,lp7463d95dbdr268,lp7463d95dbdr358,lp7463d95dbdr413,lp7463d95dbdr419],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,88372338,206345145,6498083776,67351737,2545781152,315094575]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr417,lp7463d95dbdr268,lp7463d95dbdr354,lp7463d95dbdr418,lp7463d95dbdr419],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,88372338,2339436007,6498083776,67351737,206345145,315094575]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr268,lp7463d95dbdr419,lp7463d95dbdr417,lp7463d95dbdr412,lp7463d95dbdr421],[3,2495732048,-411260564,7587294352,2495732048,206345145,473607126,2495732048,1241511360,2595830256,404110422,88372338,6498083776,315094575,2545781152,2545781152,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr313,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr417,lp7463d95dbdr412,lp7463d95dbdr349],[3,2495732048,-411260564,7587294352,2495732048,473607126,2495732048,1241511360,2595830256,404110422,206345145,88372338,6498083776,315094575,2545781152,2545781152,67351737]⟩]
private theorem lp7463d95dbdk20:FQ.allOk 16 lp7463d95dbdc20=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc21:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr412,lp7463d95dbdr419,lp7463d95dbdr358,lp7463d95dbdr413,lp7463d95dbdr348],[3,2495732048,-411260564,7587294352,2495732048,206345145,473607126,2495732048,1241511360,2595830256,404110422,6498083776,2545781152,315094575,67351737,2545781152,88372338]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr412,lp7463d95dbdr419,lp7463d95dbdr354,lp7463d95dbdr417,lp7463d95dbdr348],[3,2495732048,-411260564,7587294352,2495732048,206345145,473607126,2495732048,1241511360,2595830256,404110422,6498083776,2545781152,315094575,67351737,2545781152,88372338]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr412,lp7463d95dbdr421,lp7463d95dbdr418,lp7463d95dbdr416,lp7463d95dbdr348],[3,2495732048,-411260564,7587294352,2495732048,2024341432,473607126,2495732048,1241511360,2595830256,404110422,6498083776,2545781152,67351737,206345145,315094575,88372338]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr348,lp7463d95dbdr422,lp7463d95dbdr412,lp7463d95dbdr349],[3,2495732048,-411260564,7587294352,2495732048,473607126,2495732048,1241511360,2595830256,404110422,206345145,6498083776,315094575,88372338,2545781152,2545781152,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr413,lp7463d95dbdr348],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,206345145,6498083776,315094575,67351737,2545781152,88372338]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr354,lp7463d95dbdr417,lp7463d95dbdr348],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,206345145,6498083776,315094575,67351737,2545781152,88372338]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr421,lp7463d95dbdr347,lp7463d95dbdr268,lp7463d95dbdr422,lp7463d95dbdr348],[3,2495732048,-411260564,7587294352,2495732048,2545781152,473607126,2495732048,1241511360,2595830256,404110422,206345145,67351737,315094575,6498083776,2545781152,88372338]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr412,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr331,lp7463d95dbdr347,lp7463d95dbdr348,lp7463d95dbdr423,lp7463d95dbdr349],[3,2495732048,-411260564,7587294352,2545781152,3211433706,2495732048,2495732048,1241511360,2595830256,404110422,206345145,473607126,315094575,88372338,2545781152,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr351,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr331,lp7463d95dbdr347,lp7463d95dbdr348,lp7463d95dbdr423,lp7463d95dbdr412,lp7463d95dbdr349],[3,2495732048,7587294352,-411260564,3211433706,2495732048,2495732048,1241511360,2595830256,404110422,206345145,473607126,315094575,88372338,2545781152,2545781152,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr317,lp7463d95dbdr38,lp7463d95dbdr286,lp7463d95dbdr331,lp7463d95dbdr97,lp7463d95dbdr335,lp7463d95dbdr353,lp7463d95dbdr424,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr354,lp7463d95dbdr425,lp7463d95dbdr355],[1,6722017600,9217749648,865276752,157869042,5442903728,6061941998,413837120,2495732048,134703474,105031525,68781715,29457446,22450579,2495732048,-450227055]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr404,lp7463d95dbdr426,lp7463d95dbdr427,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr428,lp7463d95dbdr355,lp7463d95dbdr424,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr354,lp7463d95dbdr245],[1,1192740496,157869042,288425584,37322304,325747888,651495776,5130600464,2132661856,245812353,-614173472,134703474,105031525,68781715,29457446,22450579,125411536]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr380,lp7463d95dbdr180,lp7463d95dbdr424,lp7463d95dbdr338,lp7463d95dbdr355,lp7463d95dbdr335,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr404,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr354,lp7463d95dbdr287,lp7463d95dbdr331],[1,1216478128,514215424,-288425584,288425584,13799217,493626734,928052544,2432956256,288425584,134703474,105031525,68781715,29457446,22450579,928052544,157869042]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr100,lp7463d95dbdr338,lp7463d95dbdr424,lp7463d95dbdr84,lp7463d95dbdr380,lp7463d95dbdr335,lp7463d95dbdr355,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr354,lp7463d95dbdr429,lp7463d95dbdr331],[1,413837120,5442903728,2495732048,7938635776,5856740848,6061941998,-450227055,865276752,134703474,105031525,68781715,29457446,22450579,2495732048,157869042]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr404,lp7463d95dbdr424,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr245,lp7463d95dbdr421,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr414,lp7463d95dbdr393,lp7463d95dbdr268,lp7463d95dbdr430],[5,5091562304,-5091562304,5856740848,5856740848,5091562304,789345210,2069185600,112252895,10948303152,673517370,525157625,343908575,147287230,4041389888,677235149]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr243,lp7463d95dbdr404,lp7463d95dbdr362,lp7463d95dbdr58,lp7463d95dbdr317,lp7463d95dbdr431,lp7463d95dbdr405,lp7463d95dbdr432,lp7463d95dbdr245,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr433],[1,157869042,288425584,2495732048,4470596384,921260208,307086736,632834624,3472975712,3579726096,134703474,105031525,68781715,29457446,22450579,-450227055]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr357,lp7463d95dbdr404,lp7463d95dbdr280,lp7463d95dbdr338,lp7463d95dbdr424,lp7463d95dbdr335,lp7463d95dbdr431,lp7463d95dbdr84,lp7463d95dbdr331,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr433],[1,288425584,288425584,5630951008,802641008,2495732048,2349731822,928052544,514215424,157869042,134703474,105031525,68781715,29457446,22450579,-450227055]⟩]
private theorem lp7463d95dbdk21:FQ.allOk 16 lp7463d95dbdc21=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc22:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr404,lp7463d95dbdr317,lp7463d95dbdr434,lp7463d95dbdr432,lp7463d95dbdr431,lp7463d95dbdr243,lp7463d95dbdr268,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr433],[3,17570222544,2595830256,7487196144,25057418688,3361008800,473607126,9758994368,30425117392,50114837376,404110422,315094575,206345145,88372338,67351737,-1350681165]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr100,lp7463d95dbdr84,lp7463d95dbdr424,lp7463d95dbdr335,lp7463d95dbdr245,lp7463d95dbdr331,lp7463d95dbdr362,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr429,lp7463d95dbdr433],[3,-5856740848,1630455296,1630455296,6472344298,1241511360,473607126,5856740848,2595830256,404110422,315094575,206345145,88372338,67351737,1630455296,-1350681165]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr404,lp7463d95dbdr424,lp7463d95dbdr317,lp7463d95dbdr407,lp7463d95dbdr362,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr370,lp7463d95dbdr406],[3,1971361144,-1971361144,1971361144,-473607126,1354470298,2701362330,1241511360,2701362330,3318253176,404110422,315094575,206345145,88372338,67351737,-731288582]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr404,lp7463d95dbdr408,lp7463d95dbdr317,lp7463d95dbdr362,lp7463d95dbdr424,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr370,lp7463d95dbdr409],[3,1971361144,157869042,1971361144,1354470298,-1971361144,2701362330,1241511360,2701362330,3318253176,404110422,315094575,206345145,88372338,67351737,-573419540]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr404,lp7463d95dbdr424,lp7463d95dbdr317,lp7463d95dbdr362,lp7463d95dbdr410,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr370,lp7463d95dbdr411],[3,1971361144,-1971361144,1971361144,1354470298,473607126,2701362330,1241511360,2701362330,3318253176,404110422,315094575,206345145,88372338,67351737,257681456]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr402,lp7463d95dbdr435,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr317,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr368,lp7463d95dbdr369,lp7463d95dbdr370,lp7463d95dbdr371],[5,247469777,4860027552,3091843680,5435811424,283600360,5435811424,4860027552,4860027552,32218420019200,10295838976,491614075,153171440,196844490,59621910,4955501264]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr402,lp7463d95dbdr245,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr435,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr368,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr371],[5,5435811424,444314267,3091843680,4860027552,283600360,5435811424,4860027552,4860027552,32218420019200,10295838976,491614075,153171440,196844490,59621910,4955501264]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr273,lp7463d95dbdr245,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr435,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr276,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr371],[5,5435811424,903828587,3091843680,4860027552,283600360,5435811424,4860027552,4860027552,32218420019200,10295838976,491614075,153171440,196844490,59621910,4955501264]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr435,lp7463d95dbdr245,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr371,lp7463d95dbdr123,lp7463d95dbdr262,lp7463d95dbdr264,lp7463d95dbdr372,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr275],[5,5435811424,4860027552,3091843680,4860027552,283600360,5435811424,4860027552,4955501264,10295838976,32218420019200,491614075,153171440,196844490,59621910,444314267]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr413,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr416,lp7463d95dbdr371],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,711681777,30634288,39368898,11924382,98322815,2287107600]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr417,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,30634288,39368898,11924382,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr413,lp7463d95dbdr358,lp7463d95dbdr436,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,39368898,810004592,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr413,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr84,lp7463d95dbdr347],[1,763160448,75059196,3240018368,810004592,56720072,763160448,810004592,618368736,6443255579472,428424368,11924382,2287107600,30634288,39368898,1620009184,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr413,lp7463d95dbdr436,lp7463d95dbdr347],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,30634288,39368898,810004592,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr417,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,30634288,39368898,11924382,98322815]⟩]
private theorem lp7463d95dbdk22:FQ.allOk 16 lp7463d95dbdc22=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc23:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr417,lp7463d95dbdr358,lp7463d95dbdr436,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,39368898,810004592,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr84,lp7463d95dbdr417,lp7463d95dbdr347],[1,763160448,75059196,3240018368,810004592,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,30634288,39368898,1620009184,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr417,lp7463d95dbdr436,lp7463d95dbdr347],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,30634288,39368898,810004592,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,30634288,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,30634288,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr413,lp7463d95dbdr436,lp7463d95dbdr358,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,39368898,810004592,810004592,11924382,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr347],[1,763160448,75059196,3240018368,810004592,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,30634288,39368898,1620009184,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr422,lp7463d95dbdr436,lp7463d95dbdr347],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,30634288,39368898,810004592,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,98322815,11924382,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,98322815,11924382,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr422,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,30634288,98322815,11924382,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr413,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr84,lp7463d95dbdr378],[1,763160448,75059196,3240018368,810004592,56720072,763160448,810004592,618368736,6443255579472,428424368,11924382,2287107600,30634288,98322815,1620009184,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr413,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr378],[1,763160448,75059196,3240018368,56720072,763160448,810004592,618368736,6443255579472,428424368,11924382,2287107600,30634288,98322815,1620009184,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr413,lp7463d95dbdr436,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,30634288,98322815,810004592,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr417,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,810004592,2287107600,39368898,11924382,98322815]⟩]
private theorem lp7463d95dbdk23:FQ.allOk 16 lp7463d95dbdc23=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc24:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr413,lp7463d95dbdr358,lp7463d95dbdr436,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,39368898,810004592,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr413,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr84,lp7463d95dbdr347],[1,763160448,75059196,3240018368,810004592,56720072,763160448,810004592,618368736,6443255579472,428424368,11924382,30634288,2287107600,39368898,1620009184,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr413,lp7463d95dbdr436,lp7463d95dbdr347],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,30634288,2287107600,39368898,810004592,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr417,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,810004592,2287107600,39368898,11924382,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr417,lp7463d95dbdr358,lp7463d95dbdr436,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,39368898,810004592,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr84,lp7463d95dbdr417,lp7463d95dbdr347],[1,763160448,75059196,3240018368,810004592,56720072,763160448,618368736,6443255579472,428424368,11924382,30634288,2287107600,39368898,1620009184,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr417,lp7463d95dbdr436,lp7463d95dbdr347],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,30634288,2287107600,39368898,810004592,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr436,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,30634288,810004592,2287107600,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr436,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,30634288,810004592,2287107600,39368898,11924382,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr417,lp7463d95dbdr436,lp7463d95dbdr358,lp7463d95dbdr419],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,39368898,810004592,810004592,11924382,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr347],[1,763160448,75059196,3240018368,810004592,56720072,763160448,618368736,6443255579472,428424368,11924382,30634288,2287107600,39368898,1620009184,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr422,lp7463d95dbdr436,lp7463d95dbdr347],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,30634288,2287107600,39368898,810004592,810004592,98322815]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,98322815,11924382,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,98322815,11924382,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr422,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,30634288,2287107600,98322815,11924382,810004592,39368898]⟩]
private theorem lp7463d95dbdk24:FQ.allOk 16 lp7463d95dbdc24=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc25:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr417,lp7463d95dbdr436,lp7463d95dbdr378],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,30634288,2287107600,98322815,810004592,810004592,39368898]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr419,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr419,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr416,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,711681777,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,39368898,11924382,98322815,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr413,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr84,lp7463d95dbdr379],[1,763160448,75059196,3240018368,810004592,56720072,763160448,810004592,618368736,6443255579472,428424368,11924382,2287107600,98322815,39368898,1620009184,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr413,lp7463d95dbdr436,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,98322815,39368898,810004592,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr419,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr419,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr416,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,711681777,56720072,763160448,618368736,6443255579472,428424368,2287107600,810004592,39368898,11924382,98322815,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr417,lp7463d95dbdr436,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,98322815,39368898,810004592,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr422,lp7463d95dbdr436,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,98322815,39368898,810004592,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,39368898,98322815,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,39368898,98322815,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr422,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,39368898,98322815,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr422,lp7463d95dbdr436,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,56720072,763160448,618368736,6443255579472,428424368,11924382,2287107600,39368898,98322815,810004592,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,98322815,39368898,11924382,810004592,30634288]⟩]
private theorem lp7463d95dbdk25:FQ.allOk 16 lp7463d95dbdc25=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc26:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr422,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr413,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr417,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr422,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,56720072,763160448,618368736,6443255579472,428424368,2287107600,98322815,39368898,11924382,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr439,lp7463d95dbdr379],[1,763160448,75059196,3240018368,1620009184,810004592,896190696,763160448,618368736,6443255579472,428424368,11924382,56720072,39368898,98322815,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr351,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr439,lp7463d95dbdr436,lp7463d95dbdr379],[1,763160448,3240018368,75059196,896190696,763160448,1620009184,618368736,6443255579472,428424368,11924382,56720072,39368898,98322815,810004592,810004592,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr439,lp7463d95dbdr436,lp7463d95dbdr351,lp7463d95dbdr379],[1,763160448,3240018368,896190696,763160448,1620009184,618368736,6443255579472,428424368,11924382,56720072,39368898,98322815,810004592,810004592,75059196,30634288]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr440,lp7463d95dbdr287,lp7463d95dbdr404,lp7463d95dbdr317,lp7463d95dbdr123,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr262,lp7463d95dbdr371,lp7463d95dbdr427,lp7463d95dbdr264,lp7463d95dbdr441,lp7463d95dbdr267,lp7463d95dbdr358,lp7463d95dbdr275],[5,-4860027552,2343967744,1768183872,7951871232,1020307936,283600360,8527655104,32218420019200,4955501264,3091843680,491614075,153171440,196844490,59621910,903828587]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr38,lp7463d95dbdr404,lp7463d95dbdr353,lp7463d95dbdr375,lp7463d95dbdr314,lp7463d95dbdr374,lp7463d95dbdr338,lp7463d95dbdr89,lp7463d95dbdr283,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr440,lp7463d95dbdr358,lp7463d95dbdr355],[9,18431703808,7725292768,20591677952,2570546208,10295838976,2924623848,57993156034560,510480648,4730520352,7725292768,884905335,275708592,354320082,-2570546208,107319438,597307559]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr317,lp7463d95dbdr38,lp7463d95dbdr262,lp7463d95dbdr374,lp7463d95dbdr97,lp7463d95dbdr375,lp7463d95dbdr353,lp7463d95dbdr440,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr425,lp7463d95dbdr358,lp7463d95dbdr355],[1,6292660160,8582141504,6443255579472,56720072,4817442688,5475153384,618368736,2289481344,428424368,98322815,30634288,39368898,2289481344,11924382,-362815425]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr262,lp7463d95dbdr353,lp7463d95dbdr427,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr428,lp7463d95dbdr355,lp7463d95dbdr440,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr97],[1,383659808,56720072,6443255579472,141913352,476455384,952910768,4386838624,1336570576,209554911,-476455384,428424368,98322815,30634288,39368898,11924382,238480000]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr100,lp7463d95dbdr338,lp7463d95dbdr440,lp7463d95dbdr84,lp7463d95dbdr380,lp7463d95dbdr375,lp7463d95dbdr355,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr305,lp7463d95dbdr272,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr374],[1,1475217472,4817442688,2289481344,7106924032,5435811424,5475153384,-362815425,6443255579472,428424368,98322815,30634288,39368898,2289481344,11924382,56720072]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr404,lp7463d95dbdr440,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr245,lp7463d95dbdr371,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr264,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr370,lp7463d95dbdr430],[5,4860027552,-4860027552,5435811424,5435811424,4860027552,283600360,3091843680,4955501264,32218420019200,10295838976,491614075,153171440,196844490,59621910,903828587]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr245,lp7463d95dbdr307,lp7463d95dbdr442,lp7463d95dbdr280,lp7463d95dbdr375,lp7463d95dbdr440,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr264,lp7463d95dbdr271,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr433],[3,422473600,1285273104,1432632608,8595795648,5553837304,4297897824,170160216,2570546208,19329766738416,294968445,91902864,118106694,35773146,-1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr100,lp7463d95dbdr84,lp7463d95dbdr440,lp7463d95dbdr375,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr271,lp7463d95dbdr393,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr433],[3,-2865265216,1432632608,1432632608,5553837304,1855106208,170160216,5435811424,19329766738416,1285273104,294968445,91902864,118106694,1432632608,35773146,-1088446275]⟩]
private theorem lp7463d95dbdk26:FQ.allOk 16 lp7463d95dbdc26=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc27:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr307,lp7463d95dbdr442,lp7463d95dbdr280,lp7463d95dbdr375,lp7463d95dbdr440,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr245,lp7463d95dbdr283,lp7463d95dbdr274,lp7463d95dbdr267,lp7463d95dbdr370,lp7463d95dbdr342],[3,1285273104,1432632608,8595795648,5553837304,4297897824,170160216,2570546208,19329766738416,422473600,294968445,91902864,118106694,35773146,1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr100,lp7463d95dbdr84,lp7463d95dbdr440,lp7463d95dbdr375,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr362,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr274,lp7463d95dbdr267,lp7463d95dbdr429,lp7463d95dbdr370,lp7463d95dbdr342],[3,-2865265216,1432632608,1432632608,5553837304,1855106208,170160216,5435811424,19329766738416,1285273104,294968445,91902864,118106694,1432632608,35773146,1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr404,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr392,lp7463d95dbdr443,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr391],[5,4860027552,-4860027552,4860027552,-283600360,903828587,5435811424,3091843680,5435811424,32218420019200,10295838976,491614075,153171440,196844490,59621910,-5239101624]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr404,lp7463d95dbdr392,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr89,lp7463d95dbdr391,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr264,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr394],[5,5435811424,4860027552,-283600360,-4860027552,4860027552,5435811424,-5239101624,3091843680,32218420019200,10295838976,491614075,153171440,196844490,59621910,903828587]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr392,lp7463d95dbdr317,lp7463d95dbdr391,lp7463d95dbdr405,lp7463d95dbdr442,lp7463d95dbdr280,lp7463d95dbdr338,lp7463d95dbdr314,lp7463d95dbdr440,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr404,lp7463d95dbdr358,lp7463d95dbdr444],[3,-170160216,422473600,5553837304,428424368,2717905712,16735858640,862799504,19331052011520,6868444032,294968445,91902864,118106694,856848736,35773146,1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr440,lp7463d95dbdr445,lp7463d95dbdr392,lp7463d95dbdr434,lp7463d95dbdr280,lp7463d95dbdr391,lp7463d95dbdr84,lp7463d95dbdr442,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr444],[5,11013031584,4718618816,-283600360,434375136,31463300800,12402141384,868750272,3526218816,32216277897360,2142121840,491614075,153171440,196844490,59621910,1814077125]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr392,lp7463d95dbdr440,lp7463d95dbdr391,lp7463d95dbdr405,lp7463d95dbdr442,lp7463d95dbdr3,lp7463d95dbdr280,lp7463d95dbdr446,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr444],[9,-510480648,20605332096,16661511912,3855819312,8153717136,2130220304,57496740944,862799504,57989300215248,3855819312,884905335,275708592,354320082,107319438,3265338825]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr280,lp7463d95dbdr391,lp7463d95dbdr317,lp7463d95dbdr338,lp7463d95dbdr442,lp7463d95dbdr392,lp7463d95dbdr440,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr447,lp7463d95dbdr358,lp7463d95dbdr444],[3,13736888064,5553837304,422473600,4718618816,4003178816,-170160216,9438990240,19329766738416,1285273104,294968445,91902864,118106694,2570546208,35773146,1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr392,lp7463d95dbdr440,lp7463d95dbdr391,lp7463d95dbdr442,lp7463d95dbdr245,lp7463d95dbdr338,lp7463d95dbdr447,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr444],[3,-170160216,9438990240,5553837304,4003178816,422473600,5141092416,2570546208,13736888064,19329766738416,1285273104,294968445,91902864,118106694,35773146,1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr392,lp7463d95dbdr391,lp7463d95dbdr448,lp7463d95dbdr84,lp7463d95dbdr338,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr444],[1,2289481344,1475217472,-56720072,5475153384,5435811424,8582141504,4817442688,6443255579472,428424368,98322815,30634288,39368898,2289481344,11924382,362815425]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr404,lp7463d95dbdr449,lp7463d95dbdr317,lp7463d95dbdr396,lp7463d95dbdr440,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr382],[15,14580082656,283600360,14580082656,2711485761,-14580082656,16307434272,9275531040,16307434272,96655260057600,30887516928,1474842225,459514320,590533470,178865730,-15433704512]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr450,lp7463d95dbdr449,lp7463d95dbdr317,lp7463d95dbdr440,lp7463d95dbdr382,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr384],[3,16307434272,56720072,4425652416,6868444032,16482180224,14452328064,25746424512,19329766738416,1285273104,294968445,91902864,118106694,6868444032,35773146,-1088446275]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr404,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr362,lp7463d95dbdr410,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr302,lp7463d95dbdr303,lp7463d95dbdr358,lp7463d95dbdr451],[3,1469890792,-1469890792,1469890792,1807657174,170160216,2176892550,1855106208,2176892550,19331052011520,1839126168,294968445,91902864,118106694,35773146,81049280]⟩,⟨[lp7463d95dbdr312,lp7463d95dbdr245,lp7463d95dbdr289,lp7463d95dbdr400,lp7463d95dbdr243,lp7463d95dbdr280,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr399,lp7463d95dbdr269,lp7463d95dbdr270,lp7463d95dbdr284,lp7463d95dbdr401,lp7463d95dbdr299,lp7463d95dbdr290],[1,305498720,562361376,256862656,12922858,610997440,256862656,625637060528,24318032,256862656,5533356,10827372,2674198,256862656,1639547,-113402244]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr402,lp7463d95dbdr435,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr317,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr325,lp7463d95dbdr358,lp7463d95dbdr371],[5,35247788,402770848,123060320,562361376,64614290,562361376,402770848,402770848,3128306892800,965132224,27666780,54136860,13370990,8197735,395729616]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr435,lp7463d95dbdr338,lp7463d95dbdr405,lp7463d95dbdr336,lp7463d95dbdr371,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr307,lp7463d95dbdr262,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr387],[1,42070168,42070168,42070168,3813344,2177920,98373160,175434632,94559816,12922858,24318032,625637060528,5533356,10827372,2674198,1639547,62868888]⟩]
private theorem lp7463d95dbdk27:FQ.allOk 16 lp7463d95dbdc27=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc28:List FQ.C:=[⟨[lp7463d95dbdr386,lp7463d95dbdr391,lp7463d95dbdr287,lp7463d95dbdr404,lp7463d95dbdr392,lp7463d95dbdr317,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr435,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr275],[5,-460343906,562361376,402770848,-64614290,402770848,562361376,123060320,402770848,3128306892800,965132224,27666780,54136860,13370990,8197735,35247788]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr435,lp7463d95dbdr449,lp7463d95dbdr317,lp7463d95dbdr275,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr382],[15,1208312544,64614290,1208312544,105743364,1687084128,1687084128,1208312544,369180960,9384920678400,2895396672,83000340,162410580,40112970,24593205,-1316417428]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr404,lp7463d95dbdr275,lp7463d95dbdr245,lp7463d95dbdr410,lp7463d95dbdr435,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr333,lp7463d95dbdr358,lp7463d95dbdr451],[5,402770848,35247788,123060320,64614290,402770848,562361376,562361376,402770848,3128306892800,965132224,27666780,54136860,13370990,8197735,395729616]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr413,lp7463d95dbdr414,lp7463d95dbdr415,lp7463d95dbdr371,lp7463d95dbdr416,lp7463d95dbdr389],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,184785356,32482116,8022594,559654448,16600068,4918641]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr389,lp7463d95dbdr417,lp7463d95dbdr415,lp7463d95dbdr371,lp7463d95dbdr418,lp7463d95dbdr419],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,4918641,168903308,8022594,559654448,32482116,16600068]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr389,lp7463d95dbdr415,lp7463d95dbdr413,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr419],[3,256862656,19757480,805541696,402770848,32482116,38768574,256862656,73836192,1876911181584,72954096,4918641,8022594,201385424,559654448,201385424,16600068]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr415,lp7463d95dbdr413,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr347],[3,256862656,19757480,805541696,402770848,38768574,256862656,73836192,1876911181584,72954096,32482116,4918641,8022594,201385424,559654448,201385424,16600068]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr313,lp7463d95dbdr265,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr413,lp7463d95dbdr419],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,8022594,32482116,4918641,559654448,201385424,16600068]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr313,lp7463d95dbdr417,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr418,lp7463d95dbdr419],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,8022594,168903308,4918641,559654448,32482116,16600068]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr313,lp7463d95dbdr436,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr416,lp7463d95dbdr418],[3,256862656,19757480,805541696,402770848,152303240,38768574,256862656,73836192,1876911181584,72954096,8022594,201385424,4918641,559654448,16600068,32482116]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr313,lp7463d95dbdr389,lp7463d95dbdr417,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr347],[3,256862656,19757480,805541696,402770848,38768574,256862656,73836192,1876911181584,72954096,32482116,8022594,4918641,201385424,559654448,201385424,16600068]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr389,lp7463d95dbdr436,lp7463d95dbdr419,lp7463d95dbdr371,lp7463d95dbdr413,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,32482116,38768574,256862656,73836192,1876911181584,72954096,4918641,201385424,16600068,559654448,201385424,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr389,lp7463d95dbdr436,lp7463d95dbdr419,lp7463d95dbdr371,lp7463d95dbdr417,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,32482116,38768574,256862656,73836192,1876911181584,72954096,4918641,201385424,16600068,559654448,201385424,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr389,lp7463d95dbdr436,lp7463d95dbdr418,lp7463d95dbdr371,lp7463d95dbdr416,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,152303240,38768574,256862656,73836192,1876911181584,72954096,4918641,201385424,32482116,559654448,16600068,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr422,lp7463d95dbdr371,lp7463d95dbdr436,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,38768574,256862656,73836192,1876911181584,72954096,32482116,4918641,16600068,201385424,559654448,201385424,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr371,lp7463d95dbdr413,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,32482116,4918641,16600068,559654448,201385424,8022594]⟩]
private theorem lp7463d95dbdk28:FQ.allOk 16 lp7463d95dbdc28=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc29:List FQ.C:=[⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr371,lp7463d95dbdr417,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,32482116,4918641,16600068,559654448,201385424,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr371,lp7463d95dbdr422,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,201385424,38768574,256862656,73836192,1876911181584,72954096,32482116,4918641,16600068,559654448,201385424,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr439,lp7463d95dbdr374,lp7463d95dbdr348],[3,256862656,19757480,805541696,402770848,201385424,207118674,256862656,73836192,1876911181584,72954096,32482116,4918641,16600068,201385424,38768574,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr351,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr439,lp7463d95dbdr374,lp7463d95dbdr436,lp7463d95dbdr348],[3,256862656,805541696,19757480,207118674,256862656,402770848,73836192,1876911181584,72954096,32482116,4918641,16600068,201385424,38768574,201385424,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr38,lp7463d95dbdr404,lp7463d95dbdr353,lp7463d95dbdr375,lp7463d95dbdr314,lp7463d95dbdr374,lp7463d95dbdr338,lp7463d95dbdr89,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr440,lp7463d95dbdr355,lp7463d95dbdr377],[9,1332548992,819224032,1930264448,145908192,965132224,329539638,5630952407040,116305722,743623648,819224032,49800204,97446348,24067782,-145908192,39136142,14755923]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr317,lp7463d95dbdr38,lp7463d95dbdr262,lp7463d95dbdr374,lp7463d95dbdr97,lp7463d95dbdr375,lp7463d95dbdr353,lp7463d95dbdr440,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr425,lp7463d95dbdr355,lp7463d95dbdr377],[1,610997440,867860096,625637060528,12922858,537749312,582764870,24612064,256862656,24318032,5533356,10827372,2674198,256862656,-41163986,1639547]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr84,lp7463d95dbdr97,lp7463d95dbdr262,lp7463d95dbdr426,lp7463d95dbdr427,lp7463d95dbdr89,lp7463d95dbdr280,lp7463d95dbdr428,lp7463d95dbdr355,lp7463d95dbdr440,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr243,lp7463d95dbdr377],[1,92937824,24024000,625637060528,16369144,40981208,81962416,447072608,174900240,23051678,-40981208,24318032,5533356,10827372,2674198,12922858,1639547]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr100,lp7463d95dbdr338,lp7463d95dbdr440,lp7463d95dbdr84,lp7463d95dbdr380,lp7463d95dbdr375,lp7463d95dbdr355,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr267,lp7463d95dbdr429,lp7463d95dbdr374,lp7463d95dbdr377],[1,73248128,537749312,256862656,794611968,562361376,582764870,-41163986,625637060528,24318032,5533356,10827372,2674198,256862656,12922858,1639547]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr404,lp7463d95dbdr440,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr245,lp7463d95dbdr389,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr264,lp7463d95dbdr414,lp7463d95dbdr393,lp7463d95dbdr371,lp7463d95dbdr430],[5,402770848,-402770848,562361376,562361376,402770848,64614290,123060320,8197735,3128306892800,965132224,27666780,54136860,13370990,395729616,75360758]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr404,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr392,lp7463d95dbdr443,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr391],[5,402770848,-402770848,402770848,-64614290,75360758,562361376,123060320,562361376,3128306892800,965132224,27666780,54136860,13370990,8197735,-460343906]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr392,lp7463d95dbdr180,lp7463d95dbdr391,lp7463d95dbdr405,lp7463d95dbdr442,lp7463d95dbdr280,lp7463d95dbdr338,lp7463d95dbdr314,lp7463d95dbdr440,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr404,lp7463d95dbdr358,lp7463d95dbdr444],[3,-38768574,134390400,623571858,24318032,281180688,1711402160,72954096,1876984135680,770587968,16600068,32482116,8022594,48636064,4918641,123491958]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr440,lp7463d95dbdr452,lp7463d95dbdr392,lp7463d95dbdr445,lp7463d95dbdr280,lp7463d95dbdr391,lp7463d95dbdr453,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr444],[1,128431328,232250592,-12922858,409317984,482566112,325902214,128431328,625637060528,24318032,5533356,10827372,2674198,1639547,41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr440,lp7463d95dbdr434,lp7463d95dbdr392,lp7463d95dbdr448,lp7463d95dbdr280,lp7463d95dbdr391,lp7463d95dbdr180,lp7463d95dbdr84,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr444],[1,128431328,128431328,-12922858,177067392,610997440,325902214,24024000,256862656,625637060528,24318032,5533356,10827372,2674198,1639547,41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr392,lp7463d95dbdr391,lp7463d95dbdr84,lp7463d95dbdr280,lp7463d95dbdr442,lp7463d95dbdr405,lp7463d95dbdr440,lp7463d95dbdr446,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr444],[3,-38768574,623571858,65275568,1902107152,281180688,72954096,770587968,69114832,1876911181584,72954096,16600068,32482116,8022594,4918641,123491958]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr280,lp7463d95dbdr391,lp7463d95dbdr180,lp7463d95dbdr338,lp7463d95dbdr442,lp7463d95dbdr392,lp7463d95dbdr440,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr447,lp7463d95dbdr358,lp7463d95dbdr444],[1,513725312,207857286,44796800,97272128,118044928,-12922858,305498720,625637060528,24318032,5533356,10827372,2674198,48636064,1639547,41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr392,lp7463d95dbdr440,lp7463d95dbdr391,lp7463d95dbdr442,lp7463d95dbdr84,lp7463d95dbdr338,lp7463d95dbdr447,lp7463d95dbdr280,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr444],[1,-12922858,305498720,207857286,118044928,44796800,142068928,48636064,468928512,625637060528,24318032,5533356,10827372,2674198,1639547,41163986]⟩]
private theorem lp7463d95dbdk29:FQ.allOk 16 lp7463d95dbdc29=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc30:List FQ.C:=[⟨[lp7463d95dbdr386,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr392,lp7463d95dbdr391,lp7463d95dbdr448,lp7463d95dbdr84,lp7463d95dbdr338,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr444],[1,256862656,73248128,-12922858,582764870,562361376,867860096,537749312,625637060528,24318032,5533356,10827372,2674198,256862656,1639547,41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr440,lp7463d95dbdr449,lp7463d95dbdr280,lp7463d95dbdr454,lp7463d95dbdr38,lp7463d95dbdr455,lp7463d95dbdr405,lp7463d95dbdr396,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr245,lp7463d95dbdr358],[6,-220041532,25845716,3665984640,148266680,1541175936,1761217468,220041532,193320451,3753822363168,145908192,33200136,64964232,16045188,295939064,9837282]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr449,lp7463d95dbdr404,lp7463d95dbdr429,lp7463d95dbdr317,lp7463d95dbdr382,lp7463d95dbdr440,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr100,lp7463d95dbdr262,lp7463d95dbdr245,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr456],[15,64614290,243180320,-965132224,1208312544,-1316417428,-1208312544,1687084128,1687084128,965132224,9384920678400,369180960,83000340,162410580,40112970,24593205,226082274]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr245,lp7463d95dbdr382,lp7463d95dbdr84,lp7463d95dbdr398,lp7463d95dbdr440,lp7463d95dbdr100,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr457],[1,24612064,582764870,256862656,562361376,256862656,610997440,12922858,625637060528,24318032,5533356,10827372,2674198,256862656,1639547,41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr382,lp7463d95dbdr442,lp7463d95dbdr280,lp7463d95dbdr405,lp7463d95dbdr440,lp7463d95dbdr338,lp7463d95dbdr89,lp7463d95dbdr384,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr414,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr287],[1,118263686,65728896,435490208,41116832,156069856,41116832,33597600,-24365186,12922858,625637060528,24318032,5533356,10827372,2674198,1639547,33597600]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr100,lp7463d95dbdr382,lp7463d95dbdr84,lp7463d95dbdr440,lp7463d95dbdr362,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr264,lp7463d95dbdr414,lp7463d95dbdr393,lp7463d95dbdr429,lp7463d95dbdr358,lp7463d95dbdr384],[1,-138817728,207857286,69408864,69408864,187453792,24612064,12922858,625637060528,24318032,5533356,10827372,2674198,69408864,1639547,-41163986]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr404,lp7463d95dbdr440,lp7463d95dbdr317,lp7463d95dbdr362,lp7463d95dbdr410,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr287,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr283,lp7463d95dbdr309,lp7463d95dbdr393,lp7463d95dbdr358,lp7463d95dbdr374],[3,121085296,-121085296,121085296,150721516,35051918,246983916,73836192,246983916,1876984135680,217347696,16600068,32482116,8022594,4918641,3716656]⟩]
private theorem lp7463d95dbdk30:FQ.allOk 16 lp7463d95dbdc30=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc31:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr459,lp7463d95dbdr414,lp7463d95dbdr415,lp7463d95dbdr358,lp7463d95dbdr460,lp7463d95dbdr268],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,747732951,343908575,147287230,112252895,525157625,4041389888]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr461,lp7463d95dbdr415,lp7463d95dbdr354,lp7463d95dbdr462,lp7463d95dbdr419],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,4041389888,928982001,147287230,112252895,343908575,525157625]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr464,lp7463d95dbdr415,lp7463d95dbdr418,lp7463d95dbdr416,lp7463d95dbdr421],[5,2708940596,5091562304,5856740848,403824376,789345210,5856740848,2069185600,5091562304,10948303152,673517370,4041389888,1272890576,147287230,343908575,525157625,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr458,lp7463d95dbdr415,lp7463d95dbdr419,lp7463d95dbdr459,lp7463d95dbdr421],[5,5856740848,2708940596,5091562304,343908575,789345210,5856740848,5091562304,2069185600,10948303152,673517370,4041389888,1272890576,147287230,525157625,1272890576,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr415,lp7463d95dbdr462,lp7463d95dbdr460,lp7463d95dbdr349],[3,979245356,2085758880,3190985008,1615297504,521439720,473607126,3190985008,1241511360,2085758880,3661446384,404110422,486476928,88372338,206345145,315094575,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr415,lp7463d95dbdr347,lp7463d95dbdr459,lp7463d95dbdr349],[5,5856740848,2708940596,5091562304,1272890576,789345210,5856740848,5091562304,2069185600,10948303152,673517370,343908575,4041389888,147287230,525157625,1272890576,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr265,lp7463d95dbdr268,lp7463d95dbdr358,lp7463d95dbdr459,lp7463d95dbdr419],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,147287230,343908575,4041389888,112252895,1272890576,525157625]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr461,lp7463d95dbdr268,lp7463d95dbdr354,lp7463d95dbdr462,lp7463d95dbdr419],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,147287230,928982001,4041389888,112252895,343908575,525157625]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr464,lp7463d95dbdr268,lp7463d95dbdr418,lp7463d95dbdr416,lp7463d95dbdr421],[5,2708940596,5091562304,5856740848,403824376,789345210,5856740848,2069185600,5091562304,10948303152,673517370,147287230,1272890576,4041389888,343908575,525157625,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr458,lp7463d95dbdr268,lp7463d95dbdr419,lp7463d95dbdr461,lp7463d95dbdr421],[5,5856740848,2708940596,5091562304,343908575,789345210,5856740848,5091562304,2069185600,10948303152,673517370,147287230,1272890576,4041389888,525157625,1272890576,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr313,lp7463d95dbdr268,lp7463d95dbdr462,lp7463d95dbdr460,lp7463d95dbdr349],[3,979245356,2085758880,3190985008,1615297504,521439720,473607126,3190985008,1241511360,2085758880,3661446384,404110422,88372338,486476928,206345145,315094575,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr313,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr461,lp7463d95dbdr349],[5,5856740848,2708940596,5091562304,1272890576,789345210,5856740848,5091562304,2069185600,10948303152,673517370,343908575,147287230,4041389888,525157625,1272890576,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr458,lp7463d95dbdr419,lp7463d95dbdr358,lp7463d95dbdr459,lp7463d95dbdr348],[5,2708940596,5091562304,5856740848,343908575,789345210,5856740848,2069185600,5091562304,10948303152,673517370,4041389888,1272890576,525157625,112252895,1272890576,147287230]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr458,lp7463d95dbdr419,lp7463d95dbdr354,lp7463d95dbdr461,lp7463d95dbdr348],[5,2708940596,5091562304,5856740848,343908575,789345210,5856740848,2069185600,5091562304,10948303152,673517370,4041389888,1272890576,525157625,112252895,1272890576,147287230]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr464,lp7463d95dbdr421,lp7463d95dbdr418,lp7463d95dbdr416,lp7463d95dbdr348],[5,2708940596,5091562304,5856740848,403824376,789345210,5856740848,2069185600,5091562304,10948303152,673517370,4041389888,1272890576,112252895,343908575,525157625,147287230]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr268,lp7463d95dbdr462,lp7463d95dbdr348,lp7463d95dbdr460,lp7463d95dbdr349],[3,979245356,2085758880,3190985008,1615297504,521439720,473607126,3190985008,1241511360,2085758880,3661446384,404110422,486476928,206345145,88372338,315094575,67351737]⟩]
private theorem lp7463d95dbdk31:FQ.allOk 17 lp7463d95dbdc31=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc32:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr348,lp7463d95dbdr465,lp7463d95dbdr349],[5,5856740848,2708940596,5091562304,1272890576,789345210,5856740848,5091562304,2069185600,10948303152,673517370,343908575,4041389888,525157625,147287230,1272890576,112252895]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr459,lp7463d95dbdr348],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,343908575,4041389888,525157625,112252895,1272890576,147287230]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr268,lp7463d95dbdr347,lp7463d95dbdr354,lp7463d95dbdr461,lp7463d95dbdr348],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,343908575,4041389888,525157625,112252895,1272890576,147287230]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr346,lp7463d95dbdr421,lp7463d95dbdr347,lp7463d95dbdr268,lp7463d95dbdr465,lp7463d95dbdr348],[5,2708940596,5091562304,5856740848,1272890576,789345210,5856740848,2069185600,5091562304,10948303152,673517370,343908575,112252895,525157625,4041389888,1272890576,147287230]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr458,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr376,lp7463d95dbdr268,lp7463d95dbdr462,lp7463d95dbdr348,lp7463d95dbdr460,lp7463d95dbdr349],[3,3190985008,979245356,2085758880,521439720,473607126,3190985008,2085758880,1241511360,3661446384,404110422,1615297504,486476928,206345145,88372338,315094575,67351737]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr245,lp7463d95dbdr89,lp7463d95dbdr407,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr466,lp7463d95dbdr467,lp7463d95dbdr418,lp7463d95dbdr423,lp7463d95dbdr416,lp7463d95dbdr468,lp7463d95dbdr332],[3,2495732048,-411260564,7587294352,2495732048,2280664138,1241511360,2495732048,-473607126,2595830256,404110422,88372338,67351737,206345145,1624520944,315094575,265117014,473607126]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr345,lp7463d95dbdr469,lp7463d95dbdr280,lp7463d95dbdr467,lp7463d95dbdr343,lp7463d95dbdr89,lp7463d95dbdr344,lp7463d95dbdr281,lp7463d95dbdr263,lp7463d95dbdr470,lp7463d95dbdr407,lp7463d95dbdr287,lp7463d95dbdr418,lp7463d95dbdr466,lp7463d95dbdr468,lp7463d95dbdr338,lp7463d95dbdr332],[1,227008094,105031525,6249032878,22450579,338757920,17307988,817589890,411260564,134703474,113682873,-157869042,17307988,68781715,29457446,88372338,403752770,157869042]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr469,lp7463d95dbdr317,lp7463d95dbdr467,lp7463d95dbdr351,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr470,lp7463d95dbdr407,lp7463d95dbdr471,lp7463d95dbdr418,lp7463d95dbdr466,lp7463d95dbdr468,lp7463d95dbdr332],[3,2495732048,315094575,7587294352,67351737,-411260564,2495732048,2495732048,1241511360,2595830256,404110422,341048619,-473607126,2280664138,206345145,88372338,2545781152,473607126]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr469,lp7463d95dbdr350,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr470,lp7463d95dbdr351,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr472,lp7463d95dbdr407,lp7463d95dbdr473,lp7463d95dbdr462,lp7463d95dbdr474,lp7463d95dbdr245,lp7463d95dbdr332],[3,315094575,5091562304,7587294352,7587294352,265117014,-411260564,2495732048,2495732048,2595830256,404110422,341048619,-473607126,67351737,206345145,88372338,3737243408,473607126]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr408,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr412,lp7463d95dbdr351,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr466,lp7463d95dbdr467,lp7463d95dbdr418,lp7463d95dbdr423,lp7463d95dbdr416,lp7463d95dbdr468,lp7463d95dbdr409],[3,2495732048,157869042,7587294352,2495732048,2280664138,-411260564,2495732048,1241511360,2595830256,404110422,88372338,67351737,206345145,1624520944,315094575,265117014,-315738084]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr345,lp7463d95dbdr469,lp7463d95dbdr280,lp7463d95dbdr408,lp7463d95dbdr467,lp7463d95dbdr89,lp7463d95dbdr344,lp7463d95dbdr281,lp7463d95dbdr263,lp7463d95dbdr470,lp7463d95dbdr343,lp7463d95dbdr287,lp7463d95dbdr418,lp7463d95dbdr466,lp7463d95dbdr468,lp7463d95dbdr338,lp7463d95dbdr409],[1,227008094,105031525,6249032878,52623014,22450579,17307988,817589890,411260564,134703474,113682873,338757920,17307988,68781715,29457446,88372338,403752770,-105246028]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr469,lp7463d95dbdr317,lp7463d95dbdr408,lp7463d95dbdr467,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr470,lp7463d95dbdr351,lp7463d95dbdr471,lp7463d95dbdr418,lp7463d95dbdr466,lp7463d95dbdr468,lp7463d95dbdr409],[3,2495732048,315094575,7587294352,157869042,67351737,2495732048,2495732048,1241511360,2595830256,404110422,341048619,-411260564,2280664138,206345145,88372338,2545781152,-315738084]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr469,lp7463d95dbdr350,lp7463d95dbdr338,lp7463d95dbdr84,lp7463d95dbdr470,lp7463d95dbdr473,lp7463d95dbdr89,lp7463d95dbdr287,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr472,lp7463d95dbdr351,lp7463d95dbdr408,lp7463d95dbdr462,lp7463d95dbdr474,lp7463d95dbdr245,lp7463d95dbdr409],[3,315094575,5091562304,7587294352,7587294352,265117014,67351737,2495732048,2495732048,2595830256,404110422,341048619,-411260564,157869042,206345145,88372338,3737243408,-315738084]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr410,lp7463d95dbdr412,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr293,lp7463d95dbdr263,lp7463d95dbdr466,lp7463d95dbdr467,lp7463d95dbdr418,lp7463d95dbdr376,lp7463d95dbdr416,lp7463d95dbdr468,lp7463d95dbdr344],[3,2495732048,-411260564,1842520416,473607126,656143194,2495732048,864856440,2595830256,404110422,88372338,67351737,206345145,2872386968,315094575,265117014,376654920]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr331,lp7463d95dbdr475,lp7463d95dbdr476,lp7463d95dbdr335,lp7463d95dbdr338,lp7463d95dbdr180,lp7463d95dbdr463,lp7463d95dbdr280,lp7463d95dbdr477,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr478,lp7463d95dbdr433],[3,473607126,648957564,7487196144,6472344298,1297915128,388943936,1297915128,17570222544,648957564,404110422,315094575,206345145,88372338,67351737,2928370424,-1350681165]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr424,lp7463d95dbdr180,lp7463d95dbdr280,lp7463d95dbdr357,lp7463d95dbdr335,lp7463d95dbdr331,lp7463d95dbdr84,lp7463d95dbdr479,lp7463d95dbdr480,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr434,lp7463d95dbdr433],[1,1247866024,451439632,6722017600,2113142776,3566209950,157869042,2495732048,432638376,432638376,134703474,105031525,68781715,29457446,22450579,1247866024,-450227055]⟩]
private theorem lp7463d95dbdk32:FQ.allOk 17 lp7463d95dbdc32=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc33:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr424,lp7463d95dbdr331,lp7463d95dbdr405,lp7463d95dbdr335,lp7463d95dbdr245,lp7463d95dbdr446,lp7463d95dbdr431,lp7463d95dbdr479,lp7463d95dbdr480,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr280,lp7463d95dbdr433],[3,7487196144,473607126,1297915128,6472344298,260013628,648957564,2928370424,1297915128,1297915128,404110422,315094575,206345145,88372338,67351737,20815010364,-1350681165]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr84,lp7463d95dbdr447,lp7463d95dbdr424,lp7463d95dbdr338,lp7463d95dbdr335,lp7463d95dbdr431,lp7463d95dbdr331,lp7463d95dbdr280,lp7463d95dbdr479,lp7463d95dbdr480,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr433],[3,388943936,2595830256,10083026400,5580604448,6472344298,4226285552,473607126,14585448352,1297915128,1297915128,404110422,315094575,206345145,88372338,67351737,-1350681165]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr84,lp7463d95dbdr331,lp7463d95dbdr280,lp7463d95dbdr424,lp7463d95dbdr335,lp7463d95dbdr338,lp7463d95dbdr447,lp7463d95dbdr431,lp7463d95dbdr479,lp7463d95dbdr480,lp7463d95dbdr263,lp7463d95dbdr264,lp7463d95dbdr309,lp7463d95dbdr272,lp7463d95dbdr328,lp7463d95dbdr433],[3,388943936,473607126,14585448352,10083026400,6472344298,5580604448,2595830256,4226285552,1297915128,1297915128,404110422,315094575,206345145,88372338,67351737,-1350681165]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr459,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr460,lp7463d95dbdr371],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,723392813,153171440,196844490,59621910,491614075,4955501264]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr461,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr482,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr416],[5,3615314348,4860027552,5435811424,723392813,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr358,lp7463d95dbdr419],[5,5435811424,3615314348,4860027552,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,1215006888,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr481,lp7463d95dbdr347],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,4955501264,153171440,196844490,1215006888,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr347],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,153171440,196844490,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,153171440,196844490,59621910,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr461,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr482,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr416],[5,3615314348,4860027552,5435811424,723392813,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr358,lp7463d95dbdr419],[5,5435811424,3615314348,4860027552,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,1215006888,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr481,lp7463d95dbdr347],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,4955501264,153171440,196844490,1215006888,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr347],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,153171440,196844490,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,59621910,1215006888,491614075]⟩]
private theorem lp7463d95dbdk33:FQ.allOk 17 lp7463d95dbdc33=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc34:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,59621910,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr463,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr482,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr416,lp7463d95dbdr358],[5,5435811424,3615314348,4860027552,723392813,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,491614075,59621910]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr459,lp7463d95dbdr358,lp7463d95dbdr419],[5,5435811424,3615314348,4860027552,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,4955501264,1215006888,153171440,196844490,1215006888,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr465,lp7463d95dbdr481,lp7463d95dbdr347],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,4955501264,153171440,196844490,1215006888,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr299,lp7463d95dbdr465,lp7463d95dbdr347],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,153171440,196844490,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,153171440,491614075,59621910,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,153171440,491614075,59621910,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr465,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,153171440,491614075,59621910,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr459,lp7463d95dbdr481,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,4955501264,153171440,491614075,1215006888,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr459,lp7463d95dbdr481,lp7463d95dbdr378],[5,5435811424,3615314348,4860027552,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,153171440,491614075,1215006888,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr437,lp7463d95dbdr347,lp7463d95dbdr459,lp7463d95dbdr378],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,153171440,491614075,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,4955501264,196844490,59621910,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr461,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr482,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr416],[5,3615314348,4860027552,5435811424,723392813,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr481,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr358,lp7463d95dbdr419],[5,5435811424,3615314348,4860027552,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,1215006888,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr481,lp7463d95dbdr347],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,153171440,4955501264,196844490,1215006888,1215006888,491614075]⟩]
private theorem lp7463d95dbdk34:FQ.allOk 17 lp7463d95dbdc34=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc35:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr347],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,153171440,4955501264,196844490,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,4955501264,196844490,59621910,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr461,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr482,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr416],[5,3615314348,4860027552,5435811424,723392813,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr481,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr358,lp7463d95dbdr419],[5,5435811424,3615314348,4860027552,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,1215006888,59621910,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr481,lp7463d95dbdr347],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,153171440,4955501264,196844490,1215006888,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr347],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,153171440,4955501264,196844490,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr481,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,59621910,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr481,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr419],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,59621910,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr463,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr482,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr416,lp7463d95dbdr358],[5,5435811424,3615314348,4860027552,723392813,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,153171440,1215006888,4955501264,196844490,491614075,59621910]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr465,lp7463d95dbdr481,lp7463d95dbdr347],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,153171440,4955501264,196844490,1215006888,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr299,lp7463d95dbdr465,lp7463d95dbdr347],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,153171440,4955501264,196844490,1215006888,491614075]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,4955501264,491614075,59621910,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,4955501264,491614075,59621910,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr465,lp7463d95dbdr378],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,153171440,4955501264,491614075,59621910,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr481,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr374,lp7463d95dbdr460,lp7463d95dbdr378],[3,1011760108,1179873780,2682772604,2893571252,294968445,328824528,2682772604,1855106208,1179873780,19331052011520,969075132,35773146,91902864,170160216,294968445,118106694]⟩]
private theorem lp7463d95dbdk35:FQ.allOk 17 lp7463d95dbdc35=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc36:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr374,lp7463d95dbdr460,lp7463d95dbdr376,lp7463d95dbdr378],[3,2682772604,1011760108,1179873780,294968445,328824528,2682772604,1179873780,1855106208,19331052011520,969075132,35773146,91902864,170160216,294968445,2893571252,118106694]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr438,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr461,lp7463d95dbdr378],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,153171440,4955501264,491614075,1215006888,196844490]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr419,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr419,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr482,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr416,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,723392813,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,196844490,59621910,491614075,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr481,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,59621910,4955501264,491614075,196844490,1215006888,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr459,lp7463d95dbdr379],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,491614075,196844490,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr419,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr481,lp7463d95dbdr419,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr482,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr416,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,723392813,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,1215006888,196844490,59621910,491614075,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr481,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr299,lp7463d95dbdr460,lp7463d95dbdr379],[3,1011760108,1179873780,2682772604,2893571252,294968445,328824528,2682772604,1855106208,1179873780,19331052011520,969075132,35773146,170160216,118106694,294968445,91902864]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr461,lp7463d95dbdr379],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,491614075,196844490,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr465,lp7463d95dbdr379],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,491614075,196844490,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,196844490,491614075,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,196844490,491614075,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr358,lp7463d95dbdr465,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,196844490,491614075,59621910,1215006888,153171440]⟩]
private theorem lp7463d95dbdk36:FQ.allOk 17 lp7463d95dbdc36=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc37:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr481,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr460,lp7463d95dbdr379],[3,1011760108,1179873780,2682772604,2893571252,294968445,328824528,2682772604,1855106208,1179873780,19331052011520,969075132,35773146,170160216,118106694,294968445,91902864]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr375,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr374,lp7463d95dbdr378,lp7463d95dbdr460,lp7463d95dbdr376,lp7463d95dbdr379],[3,2682772604,1011760108,1179873780,294968445,328824528,2682772604,1179873780,1855106208,19331052011520,969075132,35773146,170160216,118106694,294968445,2893571252,91902864]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr377,lp7463d95dbdr371,lp7463d95dbdr378,lp7463d95dbdr347,lp7463d95dbdr465,lp7463d95dbdr379],[5,5435811424,3615314348,4860027552,1215006888,283600360,5435811424,4860027552,3091843680,32218420019200,10295838976,59621910,4955501264,196844490,491614075,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr272,lp7463d95dbdr358,lp7463d95dbdr465,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr370,lp7463d95dbdr459,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr461,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr371,lp7463d95dbdr347,lp7463d95dbdr299,lp7463d95dbdr358,lp7463d95dbdr465,lp7463d95dbdr379],[5,3615314348,4860027552,5435811424,1215006888,283600360,5435811424,3091843680,4860027552,32218420019200,10295838976,4955501264,491614075,196844490,59621910,1215006888,153171440]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr459,lp7463d95dbdr414,lp7463d95dbdr415,lp7463d95dbdr371,lp7463d95dbdr460,lp7463d95dbdr389],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,73025932,54136860,13370990,395729616,27666780,8197735]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr461,lp7463d95dbdr415,lp7463d95dbdr371,lp7463d95dbdr462,lp7463d95dbdr419],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,8197735,46555852,13370990,395729616,54136860,27666780]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr482,lp7463d95dbdr415,lp7463d95dbdr371,lp7463d95dbdr416,lp7463d95dbdr418],[5,301443032,402770848,562361376,18889072,64614290,562361376,123060320,402770848,3128306892800,965132224,8197735,100692712,13370990,395729616,27666780,54136860]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr481,lp7463d95dbdr415,lp7463d95dbdr459,lp7463d95dbdr371,lp7463d95dbdr419],[5,562361376,301443032,402770848,54136860,64614290,562361376,402770848,123060320,3128306892800,965132224,8197735,100692712,13370990,100692712,395729616,27666780]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr415,lp7463d95dbdr371,lp7463d95dbdr460,lp7463d95dbdr462],[3,150643304,196328736,322305568,75556288,49082184,38768574,322305568,73836192,196328736,1876984135680,443078016,4918641,8022594,146770224,16600068,32482116]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr415,lp7463d95dbdr459,lp7463d95dbdr371,lp7463d95dbdr347],[5,562361376,301443032,402770848,100692712,64614290,562361376,402770848,123060320,3128306892800,965132224,54136860,8197735,13370990,100692712,395729616,27666780]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr313,lp7463d95dbdr265,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr459,lp7463d95dbdr419],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,13370990,54136860,8197735,395729616,100692712,27666780]⟩]
private theorem lp7463d95dbdk37:FQ.allOk 17 lp7463d95dbdc37=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc38:List FQ.C:=[⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr313,lp7463d95dbdr461,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr462,lp7463d95dbdr419],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,13370990,46555852,8197735,395729616,54136860,27666780]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr313,lp7463d95dbdr482,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr416,lp7463d95dbdr418],[5,301443032,402770848,562361376,18889072,64614290,562361376,123060320,402770848,3128306892800,965132224,13370990,100692712,8197735,395729616,27666780,54136860]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr313,lp7463d95dbdr389,lp7463d95dbdr371,lp7463d95dbdr460,lp7463d95dbdr462],[3,150643304,196328736,322305568,75556288,49082184,38768574,322305568,73836192,196328736,1876984135680,443078016,8022594,4918641,146770224,16600068,32482116]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr346,lp7463d95dbdr313,lp7463d95dbdr389,lp7463d95dbdr461,lp7463d95dbdr371,lp7463d95dbdr347],[5,562361376,301443032,402770848,100692712,64614290,562361376,402770848,123060320,3128306892800,965132224,54136860,13370990,8197735,100692712,395729616,27666780]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr481,lp7463d95dbdr419,lp7463d95dbdr371,lp7463d95dbdr459,lp7463d95dbdr348],[5,301443032,402770848,562361376,54136860,64614290,562361376,123060320,402770848,3128306892800,965132224,8197735,100692712,27666780,395729616,100692712,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr420,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr481,lp7463d95dbdr419,lp7463d95dbdr371,lp7463d95dbdr461,lp7463d95dbdr348],[5,301443032,402770848,562361376,54136860,64614290,562361376,123060320,402770848,3128306892800,965132224,8197735,100692712,27666780,395729616,100692712,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr422,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr463,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr482,lp7463d95dbdr418,lp7463d95dbdr371,lp7463d95dbdr416,lp7463d95dbdr348],[5,301443032,402770848,562361376,18889072,64614290,562361376,123060320,402770848,3128306892800,965132224,8197735,100692712,54136860,395729616,27666780,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr376,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr389,lp7463d95dbdr462,lp7463d95dbdr371,lp7463d95dbdr460,lp7463d95dbdr348],[3,150643304,196328736,322305568,75556288,49082184,38768574,322305568,73836192,196328736,1876984135680,443078016,4918641,32482116,146770224,16600068,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr465,lp7463d95dbdr371,lp7463d95dbdr348],[5,562361376,301443032,402770848,100692712,64614290,562361376,402770848,123060320,3128306892800,965132224,54136860,8197735,27666780,100692712,395729616,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr371,lp7463d95dbdr459,lp7463d95dbdr348],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,54136860,8197735,27666780,395729616,100692712,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr371,lp7463d95dbdr461,lp7463d95dbdr348],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,54136860,8197735,27666780,395729616,100692712,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr404,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr346,lp7463d95dbdr389,lp7463d95dbdr347,lp7463d95dbdr371,lp7463d95dbdr465,lp7463d95dbdr348],[5,301443032,402770848,562361376,100692712,64614290,562361376,123060320,402770848,3128306892800,965132224,54136860,8197735,27666780,395729616,100692712,13370990]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr243,lp7463d95dbdr89,lp7463d95dbdr404,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr376,lp7463d95dbdr389,lp7463d95dbdr462,lp7463d95dbdr460,lp7463d95dbdr371,lp7463d95dbdr348],[3,322305568,150643304,196328736,49082184,38768574,322305568,196328736,73836192,1876984135680,443078016,75556288,4918641,32482116,16600068,146770224,8022594]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr245,lp7463d95dbdr89,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr466,lp7463d95dbdr376,lp7463d95dbdr418,lp7463d95dbdr416,lp7463d95dbdr483,lp7463d95dbdr484,lp7463d95dbdr388],[3,256862656,19757480,292599864,146299932,49082184,73836192,256862656,38768574,1876911181584,72954096,8022594,256470916,32482116,16600068,4918641,24067782,85481190]⟩]
private theorem lp7463d95dbdk38:FQ.allOk 17 lp7463d95dbdc38=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc39:List FQ.C:=[⟨[lp7463d95dbdr323,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr458,lp7463d95dbdr404,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr331,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr485,lp7463d95dbdr414,lp7463d95dbdr462,lp7463d95dbdr473,lp7463d95dbdr460,lp7463d95dbdr486,lp7463d95dbdr332],[5,2708940596,5091562304,5856740848,831028886,5091562304,5856740848,2069185600,789345210,10948303152,673517370,147287230,262543104,81365471,112252895,525157625,441861690,4830735098]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr331,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr412,lp7463d95dbdr487,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr474,lp7463d95dbdr376,lp7463d95dbdr488,lp7463d95dbdr489,lp7463d95dbdr490,lp7463d95dbdr463,lp7463d95dbdr332],[1,157869042,446151540,1228346944,88372338,218714398,1123529880,1123529880,176744676,413837120,1759296024,134703474,29457446,62346772,105031525,68781715,22450579,874857592,1032726634]⟩,⟨[lp7463d95dbdr323,lp7463d95dbdr331,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr412,lp7463d95dbdr487,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr123,lp7463d95dbdr263,lp7463d95dbdr418,lp7463d95dbdr467,lp7463d95dbdr488,lp7463d95dbdr485,lp7463d95dbdr489,lp7463d95dbdr463,lp7463d95dbdr332],[7,1105083294,3372447868,8598428608,525086208,1624520944,7989402704,7989402704,1050172416,2896859840,13437314064,942924318,210778102,157154053,735220675,206202122,270693903,6498083776,7603167070]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr245,lp7463d95dbdr89,lp7463d95dbdr392,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr491,lp7463d95dbdr376,lp7463d95dbdr492,lp7463d95dbdr416,lp7463d95dbdr493,lp7463d95dbdr483,lp7463d95dbdr484,lp7463d95dbdr388],[1,763160448,75059196,1075853900,537926950,98322815,618368736,763160448,-56720072,6443255579472,428424368,39368898,1082082234,30634288,98322815,91902864,11924382,78737796,179663204]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr449,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr436,lp7463d95dbdr351,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr491,lp7463d95dbdr376,lp7463d95dbdr492,lp7463d95dbdr416,lp7463d95dbdr493,lp7463d95dbdr483,lp7463d95dbdr484,lp7463d95dbdr382],[3,2289481344,56720072,3227561700,1613780850,294968445,225177588,2289481344,1855106208,19329766738416,1285273104,118106694,3246246702,91902864,294968445,275708592,35773146,236213388,-482269540]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr287,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr84,lp7463d95dbdr410,lp7463d95dbdr436,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr307,lp7463d95dbdr491,lp7463d95dbdr376,lp7463d95dbdr492,lp7463d95dbdr416,lp7463d95dbdr493,lp7463d95dbdr483,lp7463d95dbdr484,lp7463d95dbdr451],[1,763160448,75059196,1075853900,537926950,56720072,98322815,763160448,618368736,6443255579472,428424368,39368898,1082082234,30634288,98322815,91902864,11924382,78737796,122943132]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr404,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr485,lp7463d95dbdr414,lp7463d95dbdr462,lp7463d95dbdr460,lp7463d95dbdr494,lp7463d95dbdr495,lp7463d95dbdr388],[5,301443032,402770848,562361376,60579742,402770848,562361376,123060320,64614290,3128306892800,965132224,13370990,21223898,32912962,27666780,8197735,40112970,460343906]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr496,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr474,lp7463d95dbdr376,lp7463d95dbdr489,lp7463d95dbdr463,lp7463d95dbdr497,lp7463d95dbdr488,lp7463d95dbdr388],[3,38768574,150643304,292599864,24067782,49082184,322305568,322305568,48135564,73836192,1876984135680,443078016,8022594,27420724,32482116,196328736,4918641,16600068,281809926]⟩,⟨[lp7463d95dbdr386,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr496,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr418,lp7463d95dbdr488,lp7463d95dbdr485,lp7463d95dbdr463,lp7463d95dbdr483,lp7463d95dbdr489,lp7463d95dbdr388],[7,90460006,388062008,682733016,42447796,128235458,770326808,770326808,84895592,172284448,4379629649920,1198373048,42447796,38733492,18719386,512941832,11476829,33343808,712397942]⟩]
private theorem lp7463d95dbdk39:FQ.allOk 18 lp7463d95dbdc39=true:=by decide +kernel
@[reducible] private noncomputable def lp7463d95dbdc40:List FQ.C:=[⟨[lp7463d95dbdr366,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr287,lp7463d95dbdr481,lp7463d95dbdr404,lp7463d95dbdr89,lp7463d95dbdr245,lp7463d95dbdr374,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr498,lp7463d95dbdr264,lp7463d95dbdr499,lp7463d95dbdr460,lp7463d95dbdr500,lp7463d95dbdr494,lp7463d95dbdr495,lp7463d95dbdr388],[5,3615314348,4860027552,5435811424,361803588,4860027552,5435811424,3091843680,283600360,32218420019200,10295838976,196844490,129810487,153171440,361803588,459514320,59621910,393688980,5239101624]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr496,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr501,lp7463d95dbdr376,lp7463d95dbdr488,lp7463d95dbdr502,lp7463d95dbdr463,lp7463d95dbdr497,lp7463d95dbdr503,lp7463d95dbdr388],[3,170160216,1641662476,3227561700,275708592,294968445,2997723788,2997723788,551417184,1855106208,19331052011520,3803635788,91902864,767398148,294968445,118106694,2124727332,35773146,236213388,2663716944]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr496,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr504,lp7463d95dbdr488,lp7463d95dbdr376,lp7463d95dbdr499,lp7463d95dbdr463,lp7463d95dbdr497,lp7463d95dbdr503,lp7463d95dbdr388],[3,170160216,1746983020,3227561700,236213388,294968445,3050384060,3050384060,472426776,1855106208,19331052011520,4277578236,118106694,294968445,583087196,91902864,2282708148,35773146,275708592,2821697760]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr496,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr504,lp7463d95dbdr376,lp7463d95dbdr499,lp7463d95dbdr505,lp7463d95dbdr463,lp7463d95dbdr497,lp7463d95dbdr488,lp7463d95dbdr388],[3,170160216,1011760108,3227561700,236213388,294968445,2682772604,2682772604,1023843960,1855106208,19331052011520,969075132,118106694,1869727292,91902864,275708592,1179873780,35773146,294968445,1718863392]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr436,lp7463d95dbdr496,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr488,lp7463d95dbdr499,lp7463d95dbdr498,lp7463d95dbdr503,lp7463d95dbdr463,lp7463d95dbdr483,lp7463d95dbdr416,lp7463d95dbdr388],[7,397040504,4853743308,7530977300,259620974,979803303,7506287604,7506287604,519241948,4328581152,45105788026880,13479539060,428638731,214440016,275582286,643320048,6492493404,83470674,259620974,7750135832]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr492,lp7463d95dbdr376,lp7463d95dbdr460,lp7463d95dbdr491,lp7463d95dbdr404,lp7463d95dbdr506,lp7463d95dbdr493,lp7463d95dbdr388],[3,170160216,1641662476,3227561700,531181833,2997723788,2997723788,551417184,1855106208,19331052011520,3803635788,91902864,767398148,294968445,118106694,2124727332,35773146,275708592,2663716944]⟩,⟨[lp7463d95dbdr366,lp7463d95dbdr374,lp7463d95dbdr351,lp7463d95dbdr317,lp7463d95dbdr481,lp7463d95dbdr287,lp7463d95dbdr89,lp7463d95dbdr84,lp7463d95dbdr245,lp7463d95dbdr262,lp7463d95dbdr123,lp7463d95dbdr498,lp7463d95dbdr460,lp7463d95dbdr376,lp7463d95dbdr507,lp7463d95dbdr404,lp7463d95dbdr506,lp7463d95dbdr493,lp7463d95dbdr388],[3,170160216,1746983020,3227561700,570677037,3050384060,3050384060,472426776,1855106208,19331052011520,4277578236,118106694,294968445,583087196,91902864,2282708148,35773146,236213388,2821697760]⟩]
private theorem lp7463d95dbdk40:FQ.allOk 19 lp7463d95dbdc40=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem trialCases73aux:MixRules62 .aux 32 ⟨2495732048,2495732048,-6722017600,1800908220,1560100580,-3361008800,-694823828,0,157869042,2947171680,0,0,-1228346944,134703474,105031525,68781715,29457446⟩ 22450579:=by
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
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 0 ζ z0x0 erz ezr h.q.hc un h.cz z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 1 ζ z0x0 erz ezr h.q.hc un z0x1 z0x2 z0x3 d0x4 d0x3
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 2 ζ erz h.q.hc ezr un h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 3 ζ d0x1 erz h.q.hc ezr un h.q.hL h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 4 ζ un h.q.hc erz ezr h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 5 ζ un h.q.hc erz ezr h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 0 d2x0 h.q.hv.1 kwz ez z0x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 0 d5x0 d3x0 d4x0)
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 6 ζ d2x0 kz h.q.hc d1x0 uk d7x0 h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 7 ζ d3x0 h.so ez d7x0 h.q.hc h.b0 h.q.hv.1 d6x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 8 ζ h.q.hi h.q.he.2 d2x0 h.q.hc d1x0 d3x0 d6x0 h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 0 ζ h.so ay d2x0 d1x0 h.q.hc h.b0 h.q.hi d3x0 d4x1 h.cz h.q.hL d0x1 z0x1 d0x2 d5x0 d0x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (8) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 9 ζ d2x0 d7x0 h.q.hc d1x0 uk h.cz h.q.hL d0x1 z0x1 d0x2 kz z0x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 10 ζ h.q.hv.1 h.so ez d7x0 h.q.hc h.b0 d6x0 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d0x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 11 ζ h.q.hi d2x0 h.q.hc d6x0 d1x0 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 ez z0x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 0 ζ h.q.he.2 d4x1 h.q.hc h.b0 d4x2 h.so d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d1x0 z0x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 1 ζ d4x1 h.q.he.2 h.so h.q.hc h.b0 d4x2 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d1x0 z0x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 0 ζ h.q.he.2 d4x1 h.q.hc h.b0 d4x2 h.so d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d1x0 z0x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 2 ζ h.q.he.2 h.so d4x1 h.q.hc h.b0 d4x2 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d1x0 z0x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 2 ζ h.q.he.2 h.so d4x1 h.q.hc h.b0 d4x2 d3x0 h.cz h.q.hL d0x1 z0x1 d0x2 d1x0 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 12 ζ h.q.he.2 d2x0 h.q.hc d3x4 d1x0 h.cz h.q.hL d0x1 z0x1 d0x2 um z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 13 ζ d2x0 h.so ez h.q.hi h.q.hc h.b0 uv d1x0 h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 14 ζ kz ez d2x1 h.q.hi h.q.hc uv d1x0 h.cz h.q.hL d0x1 z0x1 d0x2 z0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 1 h.q.hv.1 kwz ez d2x0 z0x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk12 15 ζ d0x1 h.so d2x0 d1x0 h.q.hc h.b0 d3x0 h.q.hL h.q.hX z0x1 d0x2 h.q.he.2 d0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 0 ζ d0x1 h.q.he.2 d2x0 h.q.hc d3x4 d1x0 h.q.hL h.q.hX z0x1 d0x2 um z0x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 1 ζ d0x1 kz ez h.q.hi h.q.hc uv kwz d1x0 h.q.hL h.q.hX z0x1 d0x2 z0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 2 ζ ez kwz h.q.hc h.q.hi kz uk h.cz h.q.hL h.q.hX z0x1 d0x1 uv d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 3 ζ h.q.hK d1x0 h.q.he.2 h.q.hi h.so h.q.hc h.b0 h.q.hv.2 h.cz h.q.hL h.q.hX z0x1 d0x1 uv hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 1 ζ z0x0 d1x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av un h.cz h.q.hL h.q.hX z0x1 d0x1 hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 4 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 uv h.cz h.q.hL h.q.hX z0x1 d0x2 hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 2 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d1x0 un h.cz h.q.hL h.q.hX z0x1 d0x2 hg
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 2 z0x0 d0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 3 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 4 z0x0 d0x0)
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 5 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d2x0 uv h.cz h.q.hL d1x0 z0x1 d0x2 hg
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 3 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d2x0 un h.cz h.q.hL d1x0 z0x1 d0x2 hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 6 ζ h.so z0x0 h.q.hv.2 h.q.hi gr h.q.he.2 h.b0 cm uv h.cz h.q.hL h.q.hX z0x1 d0x2 d1x0
   ·exact False.elim (FQ.f3 lp7463d95dbdk2 8 z0x0 d0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 5 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 6 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 7 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 uv h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
    ·rcases step53 r (33) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 4 ζ d1x0 ie cm z0x0 h.so h.b0 d3x0 her ef av h.cz d0x1 h.q.hX z0x2 d0x2 h.q.ha
      ·exact False.elim (FQ.f5 lp7463d95dbdk7 0 d3x3 d1x0 d3x1 d0x0 hg d2x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 8 ζ cm h.so d4x0 d3x0 h.b0 ef d2x0 h.cz d0x1 h.q.hX z0x2 d0x2 um z0x0
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 1 d5x0 h.q.he.2 d2x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 9 ζ h.q.he.2 cm ie h.q.hi h.so d3x0 h.b0 d5x0 uv h.cz d0x1 h.q.hX z0x2 d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 5 ζ d3x0 h.so av d3x1 h.q.hv.2 h.b0 h.q.he.2 d1x0 un h.cz d0x1 h.q.hX z0x2 d0x2 d0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 6 ζ d1x0 d3x1 h.q.hv.2 d0x0 h.so h.b0 av h.q.he.2 un h.cz d0x1 h.q.hX z0x2 d0x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 7 ζ av d0x0 h.q.he.2 d3x1 d1x0 h.b0 h.so h.q.hv.2 un h.cz d0x1 h.q.hX z0x2 d0x2 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 10 ζ hw ef ie h.q.he.2 gr h.b0 cm h.q.hi uv h.cz h.q.hL h.q.hX z0x2 d0x1 d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 7 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 8 d0x1 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 9 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 11 ζ hw ef ie h.q.he.2 gr h.b0 cm uv h.q.hi h.cz h.q.hL h.q.hX z0x2 d0x1 z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 10 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 11 d0x1 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 12 ζ hw ef ie h.q.he.2 gr h.b0 uv cm h.q.hi h.cz h.q.hL h.q.hX z0x1 d0x1 z0x0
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
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 0 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz d0x0 hX wax1 d0x1 lmu2 hg
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz d0x0 hX wax1 d0x1 lmu2 hg
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 1 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 9 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz hg d0x0 wax1 d0x3 xmu2 d0x1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 2 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un h.cz hg d1x0 wax1 xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 3 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 av h.q.he.2 un h.cz hg d2x0 wax1 d0x1 wax0 d0x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 10 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 uv h.cz hg wax1 d0x1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 4 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz hg wax1 xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 5 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 un h.cz d0x1 hg wax1 d0x0 wax0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 11 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 uv h.cz d0x1 hg wax1 d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 6 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax3 wax2 hg d0x1 d0x0 wax1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 12 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz wax3 wax2 hg d0x1 d0x0 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 7 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax3 d0x0 hg d0x3 xmu2 wax1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 13 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz wax3 d0x0 hg d0x3 xmu2 wax1
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 8 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax3 d1x0 hg xmu2 lmu2 d0x3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 9 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 av h.q.he.2 un h.cz wax3 d2x0 hg wax1 wax0 d0x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 14 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 uv h.cz wax3 hg wax1 wax0 d2x0 d0x3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 10 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax3 hg xmu2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 11 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 un h.cz d0x1 wax3 hg d0x0 wax0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk20 15 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 uv h.cz d0x1 wax3 hg d0x0 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 12 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av un h.cz hg d1x0 wax1 d0x1 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 0 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 uv h.cz hg d1x0 wax1 d0x1 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 13 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av un h.cz hg d1x0 wax1 d0x3 d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 1 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 uv h.cz hg d1x0 wax1 d0x3 d0x0 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 14 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av un h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 2 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 uv h.cz hg d1x0 d0x3 xmu2 lmu2 wax3
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 15 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz hg xmu2 wax3 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 0 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 un h.cz d0x1 hg d0x0 wax3 wax0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 3 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 uv h.cz d0x1 hg d0x0 wax3 wax0 d2x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 1 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax1 hg wax0 d0x1 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 4 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz wax1 hg wax0 d0x1 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 2 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax1 hg wax0 d0x3 d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 5 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz wax1 hg wax0 d0x3 d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 3 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 6 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 uv h.cz wax1 d0x3 wax0 hg d0x0 wax2
    ·rcases nu2 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk31 15 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av un h.cz hg xmu2 wax2 lmu2 d0x2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 4 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 un h.cz rv hg xmu wax2 lmu d0x2
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 13 ζ ie h.q.hs re d3x0 g0x0 uk ur h.cz wax1 cm wax0 wax2 h.q.hr d0x2
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 7 ζ h.so hk h.q.hv.2 d1x0 g0x0 h.b0 h.q.hi h.q.he.2 uv h.cz wax1 cm wax0 wax2 d4x0 d0x2
        ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 8 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 uv h.cz wax1 cm wax0 wax2 d5x0 d2x0 d0x2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 14 ζ d6x0 ie h.q.hi g0x0 h.b0 h.so uv h.cz wax1 cm wax0 wax2 hk h.q.he.2 d0x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 0 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm un h.cz y hX xmu2 y2 lmu2 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 1 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 un h.cz y rv lmu2 xmu2 y2 av g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 2 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 un h.cz xmu2 y2 lmu y xmu av g0x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7463d95dbdk0 0 d2x0 g0x0)
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 5 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.b0 d2x1 uv h.cz y y2 xmu2 d3x0 lmu2 d1x0 g0x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 6 ζ ur d3x0 d4x0 y2 h.q.hs h.b0 re uk h.cz d3x1 d2x1 h.so xmu2 y d1x0 ie g0x0
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 7 ζ h.so d3x0 h.q.hv.2 y2 hk h.b0 h.q.hi h.q.he.2 uv h.cz d3x1 d2x1 d5x0 xmu2 y d1x0 g0x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 8 ζ d3x0 d6x0 ie h.q.hi d5x1 hk h.b0 h.so uv h.cz d3x1 d2x1 y2 xmu2 y h.q.he.2 g0x0
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 9 ζ h.so d2x1 h.q.hv.2 h.q.hi d0x0 hk h.b0 h.q.he.2 uv h.cz y y2 xmu2 d3x0 lmu2 d1x0 d2x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 10 ζ ur d3x0 d4x0 d2x1 y2 h.b0 re uk h.cz d3x1 h.q.hs h.so xmu2 y d1x0 ie d2x0
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 11 ζ h.so d3x0 h.q.hv.2 d2x1 y2 h.b0 h.q.hi h.q.he.2 uv h.cz d3x1 hk d5x0 xmu2 y d1x0 d2x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d6x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 12 ζ d3x0 d6x0 ie h.q.hi d5x1 y2 h.b0 h.so uv h.cz d3x1 hk d2x1 xmu2 y h.q.he.2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 13 ζ h.so hk h.q.hv.2 d2x1 d0x0 h.b0 h.q.he.2 uv h.cz y y2 xmu2 rv lmu2 d1x0 re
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
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (31) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp7463d95dbdk10 2 h.so high.eq h.q.hv.1 h.q.ha h.b0 hg d2x0 h.q.hv.2 wax0)
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 3 d4x0 h.q.he.2 d2x0)
        ·exact False.elim (FQ.f7 lp7463d95dbdk9 0 h.q.hv.1 h.so ie h.b0 d4x0 hw h.q.hv.2 wax0)
       ·exact False.elim (FQ.f8 lp7463d95dbdk10 3 h.so h.b0 h.q.hv.2 d3x2 high.eq hg h.q.hv.1 hw wax0)
     ·exact False.elim (FQ.f5 lp7463d95dbdk7 1 d1x3 high.eq d1x1 hg hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 0 d3x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
       ·rcases step53 r (28) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp7463d95dbdk11 1 h.q.hv.1 high.eq d3x0 h.q.ha ie h.so hg d4x0 h.b0 wax0)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lp7463d95dbdk8 2 d7x0 h.q.hv.1 h.so d6x0 d4x0 h.b0 wax0)
           ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
            ·rcases splitGap53 h.modT (by decide) (0) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp7463d95dbdk1 0 d9x0 d5x0 d8x0)
             ·rcases step53 k (16) with d10x0|d10x0
              ·exact False.elim (FQ.f6 lp7463d95dbdk8 3 h.q.hv.2 d10x0 h.q.hv.1 h.b0 d4x0 h.so wax0)
              ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk16 15 ζ d7x0 d10x0 cm g0x0 h.q.hv.2 d4x0 d5x0 d3x0 h.cz h.q.hL h.q.hX wax1 d0x1 wax0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 9 ζ h.q.hv.2 d7x0 d5x0 cm d4x0 g0x0 d3x0 high.eq h.cz h.q.hL h.q.hX wax1 d0x1 d8x0 wax0
            ·exact False.elim (FQ.f9 lp7463d95dbdk11 2 h.q.hv.1 high.eq h.q.he.2 d8x1 h.q.hv.2 h.b0 h.so hg d1x0 wax0)
            ·exact False.elim (FQ.f9 lp7463d95dbdk11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 d8x2 hg d1x0 wax0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 10 ζ h.q.hi h.q.hc av d1x0 la h.b0 d2x0 d6x0 wax0 high.eq h.cz h.q.hL h.q.hX wax1 d0x1 h.q.he.2
         ·exact False.elim (FQ.f9 lp7463d95dbdk11 4 d1x0 h.so wax0 h.q.hv.2 h.b0 h.q.hv.1 d5x2 hg high.eq h.q.he.2)
      ·exact False.elim (FQ.f6 lp7463d95dbdk8 4 high.eq d2x1 d2x3 d1x0 hg h.q.he.2 wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 11 ζ d1x0 h.q.he.1 high.eq ie wax0 g0x0 h.b0 d2x0 av h.cz h.q.hL h.q.hX wax1 d0x1 h.so cm
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 12 ζ d2x0 ie high.eq h.q.hi d1x0 g0x0 wax0 uv h.cz h.q.hL h.q.hX wax1 d0x1 d2x1 cm
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 13 ζ av high.eq h.b0 h.so h.q.hv.2 h.q.hc h.q.he.2 d0x3 un h.cz wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 5 h.q.hv.2 h.q.hv.1 d3x0 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
       ·rcases step53 k (20) with d4x0|d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 0 ζ ie h.q.hv.1 d4x0 h.b0 g0x0 h.so cm d3x0 d5x0 h.cz h.q.hL wax1 wax2 d0x2 wax0
         ·exact False.elim (FQ.f9 lp7463d95dbdk11 6 h.so high.eq d1x0 d5x2 h.q.hv.2 h.b0 hg h.q.he.2 h.q.hv.1 wax0)
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·rcases step53 r (22) with d6x0|d6x0
          ·exact False.elim (FQ.f5 lp7463d95dbdk7 2 hg high.eq d4x0 h.q.ha d6x0 wax0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 1 ζ wax0 h.so d6x0 g0x0 h.b0 d2x0 cm d3x0 d5x0 h.cz h.q.hL wax1 wax2 d0x2
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 5 d1x0 high.eq h.q.he.2 d5x2 hg d4x0 wax0)
      ·exact False.elim (FQ.f6 lp7463d95dbdk8 6 d1x0 d2x1 high.eq d2x3 h.q.he.2 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 2 ζ d1x0 h.so h.q.hi h.q.hv.2 g0x0 h.b0 ie cm uv h.cz h.q.hL wax1 wax2 d0x2 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lp7463d95dbdk0 1 d2x0 d3x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 14 ζ cm d2x0 high.eq g0x0 ie h.q.he.1 av d1x0 d4x0 h.cz wax1 h.q.hX wax2 d0x2 lm wax0
        ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 14 ζ h.q.hc av high.w2 h.q.hv.1 h.q.hv.2 lm h.q.ha d5x0 h.q.he.2 h.cz wax1 h.q.hX wax2 d0x2 wax0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk21 15 ζ d5x0 av d1x0 ie high.eq g0x0 lm h.q.hi cm h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 0 ζ av h.q.hv.2 d2x1 d3x0 lm h.q.hc hg h.q.he.2 un h.cz wax1 h.q.hX wax2 d0x2 wax0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk32 15 ζ high.eq h.q.he.1 d1x0 d3x0 g0x0 cm h.q.hi d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 d2x1 wax0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 0 ζ high.eq cm h.q.ha g0x0 h.q.he.2 d2x1 lm d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 d1x0 wax0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 1 ζ h.q.hi d2x1 high.eq ie g0x0 lm cm d1x0 d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 wax0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 2 ζ h.q.hi cm d1x0 high.eq g0x0 ie d2x1 lm d2x0 ut h.cz wax1 h.q.hX wax2 d0x2 wax0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 1 ζ d1x0 h.q.hi high.eq g0x0 h.q.he.2 cm high.w2 uv h.cz wax1 h.q.hX wax2 d0x2 d1x1 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 5 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 6 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 8 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 13 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 1 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 4 d0x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 3 ζ h.q.hi h.q.he.2 ie g0x0 cm high.w2 uv h.cz h.q.hL h.q.hX y7 d0x1 high.w5 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 4 ζ ge8 h.q.he.2 h.q.hi ie g0x0 cm high.w2 uv h.cz h.q.hL h.q.hX wax1 d0x1 high.w5
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 2 ζ av high.eq h.q.hv.2 g0x1 high.w2 h.b0 h.q.he.2 h.so un h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 3 ζ av g0x1 h.q.hv.2 high.w2 high.eq h.b0 h.q.he.2 h.so un h.cz h.q.hL h.q.hX y y2 g0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 4 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so un h.cz h.q.hL h.q.hX y y2 g0x0
theorem trialCases73jpsie:JRules72 .e .psi 32 ⟨2289481344,2289481344,-6292660160,1451261700,1695068380,-3146330080,-838219644,0,56720072,2527961344,0,6443684003840,-952910768,0,98322815,0,30634288⟩ 39368898 11924382:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,eSpec] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 3 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x3 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 4 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x3 d1x4
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 5 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x4 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 6 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x3 d0x4 d1x4
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 7 ζ erz h.q.hc ezr h.pay.pole.1 un h.q.hL z0x1 d0x1 d1x1 z0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 8 ζ erz h.q.hc ezr h.pay.pole.1 un h.q.hL z0x1 d0x1 d1x2 z0x0
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 9 ζ erz h.q.hc ezr h.pay.pole.1 un h.q.hL z0x1 d0x2 d1x1 z0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 10 ζ erz h.q.hc ezr h.pay.pole.1 un h.q.hL z0x1 d0x2 d1x2 z0x0
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 11 ζ ezr h.q.hc erz h.pay.pole.1 un h.q.hL z0x1 d0x1 d1x1 z0x0
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 12 ζ ezr h.q.hc erz h.pay.pole.1 un h.q.hL z0x1 d0x1 d1x1 z0x0
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 13 ζ h.so kz kwz ez h.q.hc h.b0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d0x2 d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 14 ζ h.so kz kwz ez h.q.hc h.b0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d0x2 d1x2 z0x0
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d0x0 d1x0)
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk13 15 ζ h.so kz kwz ez h.q.hc h.b0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d0x2 d1x2 z0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 0 ζ h.so kz kwz ez h.q.hc h.b0 h.q.hi h.pay.pole.1 ut h.q.hL z0x1 d0x2 d1x2 z0x0
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d0x0 d1x0)
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d1x0 d0x0)
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d1x0 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 1 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL z0x1 d0x1 d1x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,eSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 5 ζ h.q.hi d1x0 h.q.he.2 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 h.pay.pole.1 ut h.q.hL z0x1 d0x1 jetCost hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 5 ζ z0x0 d1x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av h.pay.pole.1 un h.q.hL z0x1 d0x1 jetCost hg
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 6 ζ h.so d0x0 h.q.he.2 h.q.hi h.q.hv.2 h.q.hc h.b0 d1x0 h.pay.pole.1 ut h.q.hL z0x1 d0x2 jetCost hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 6 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d1x0 h.pay.pole.1 un h.q.hL z0x1 d0x2 jetCost hg
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 2 z0x0 d0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 3 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 4 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 7 ζ h.so z0x0 h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 d1x0 h.pay.pole.1 ut h.q.hL z0x1 d0x2 jetCost hg
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 7 ζ h.so z0x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av d1x0 h.pay.pole.1 un h.q.hL z0x1 d0x2 jetCost hg
   ·exact False.elim (FQ.f3 lp7463d95dbdk2 8 z0x0 d0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 5 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 6 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 8 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 h.pay.pole.1 ut d0x1 z0x2 d0x2 jetCost z0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 8 ζ h.so d1x0 h.q.he.2 h.q.hv.2 h.q.hc h.b0 av hg un h.pay.pole.1 d0x1 z0x2 d0x2 jetCost d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 9 ζ hw ef ie h.q.he.2 gr h.b0 cm h.q.hi h.pay.pole.1 ut h.q.hL z0x2 d0x1 jetCost d0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 7 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 8 d0x1 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 9 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 10 ζ hw ef ie h.q.he.2 gr h.b0 ut cm h.pay.pole.1 h.q.hi h.q.hL z0x2 d0x1 jetCost z0x0
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 10 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 11 d0x1 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 z0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 11 ζ hw ef ie h.q.he.2 gr h.b0 h.pay.pole.1 cm h.q.hi ut h.q.hL z0x1 d0x1 jetCost z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,eSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 3 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x0 wax1 d0x1 d1x1 lmu3 hg
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 9 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x0 wax1 d0x1 d1x1 lmu3 hg
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 4 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d1x0 wax1 d0x1 d1x3 d1x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 10 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d1x0 wax1 d0x1 d1x3 d1x1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 5 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x1 d1x3 lmu3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 6 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un hg d3x0 wax1 d0x1 d0x0 d1x3 d1x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 11 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x1 d0x0 d1x3 d3x0 d1x1
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 7 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 hg wax1 d0x1 d0x0 d3x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 12 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 d0x0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x1 h.q.hi d1x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 8 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax1 d0x1 d0x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 13 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x1 d0x0 d3x0 d1x0
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 9 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax1 d0x3 d1x1 d1x0 d0x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 14 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x3 d1x1 d1x0 d0x1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 10 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d1x0 wax1 d0x3 d1x3 d0x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk22 15 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d1x0 wax1 d0x3 d1x3 d0x1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 11 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x3 lmu3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 12 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un hg d3x0 wax1 d0x3 d0x0 d1x3 d0x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 0 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x3 d0x0 d1x3 d3x0 d0x1
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 13 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 hg wax1 d0x3 d0x0 d3x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 1 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x3 h.q.hi d0x0 d1x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 14 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax1 d0x3 d0x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 2 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x3 d0x0 d3x0 d1x0
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 15 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x1 d1x0 d0x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 3 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x3 d1x1 d1x0 d0x1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 0 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x3 d1x0 d0x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 4 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x3 d1x3 d1x0 d0x1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk33 11 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x3 lmu3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 1 ζ h.so hk h.q.hv.2 d0x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un hg d3x0 wax1 d0x3 lmu2 d1x3
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 2 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un hg d4x0 wax1 d0x3 wax0 d1x3 d0x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 5 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x3 wax0 d4x0 d1x3 d0x1
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 3 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 hg wax1 d0x3 d0x0 d3x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 6 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x3 h.q.hi d0x0 d1x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 4 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax1 d0x3 d0x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 7 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x3 d0x0 d3x0 d1x0
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 5 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax1 d0x0 d1x1 d1x0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 8 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x0 d1x1 d1x0 d0x2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 6 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax1 d0x0 d1x3 d1x0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 9 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x0 d1x3 d1x0 d0x2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 7 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax1 d0x0 d1x3 d1x0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 10 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax1 d0x0 d1x3 d1x0 d0x2
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 8 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 hg wax1 d0x0 wax0 d4x0 d0x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 11 ζ h.so hk h.q.hv.2 d4x0 h.q.hc h.b0 wax0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x0 h.q.hi d0x2
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 9 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax1 d0x0 wax0 d4x0 d0x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 12 ζ h.so hk h.q.hv.2 h.q.hc h.b0 wax0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x0 h.q.hi d4x0 d0x2
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 9 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax1 d0x0 wax0 d4x0 d0x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 12 ζ h.so hk h.q.hv.2 h.q.hc h.b0 wax0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x0 h.q.hi d4x0 d0x2
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 10 ζ h.so hk h.q.hv.2 d4x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax1 d0x0 wax0 d0x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 13 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax1 d0x0 wax0 d4x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 11 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 hg d0x1 d1x1 d1x0 wax1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 14 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x1 d1x1 d1x0 wax1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 12 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d1x0 hg d0x1 d1x3 wax1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk23 15 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 d1x0 hg d0x1 d1x3 wax1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 13 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d2x0 hg d0x1 d1x3 lmu3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 14 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un wax3 d3x0 hg d0x1 d0x0 d1x3 wax1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 0 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x1 d0x0 d1x3 d3x0 wax1
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk34 15 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 wax3 hg d0x1 d0x0 d3x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 1 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 d0x0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x1 h.q.hi d1x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 0 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 wax3 hg d0x1 d0x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 2 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x1 d0x0 d3x0 d1x0
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 1 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 hg d0x3 d1x1 d1x0 wax1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 3 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x3 d1x1 d1x0 wax1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 2 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d1x0 hg d0x3 d1x3 wax1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 4 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 d1x0 hg d0x3 d1x3 wax1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 3 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d2x0 hg d0x3 d1x3 lmu3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 4 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un wax3 d3x0 hg d0x3 d0x0 d1x3 wax1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 5 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x3 d0x0 d1x3 d3x0 wax1
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 5 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 wax3 hg d0x3 d0x0 d3x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 6 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x3 h.q.hi d0x0 d1x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 6 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 wax3 hg d0x3 d0x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 7 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x3 d0x0 d3x0 d1x0
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 7 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d2x0 hg d0x3 d1x1 d1x0 wax1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 8 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 d2x0 hg d0x3 d1x1 d1x0 wax1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 8 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d2x0 hg d0x3 d1x3 d1x0 wax1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 9 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 d2x0 hg d0x3 d1x3 d1x0 wax1
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 3 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d2x0 hg d0x3 d1x3 lmu3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 9 ζ h.so hk h.q.hv.2 d0x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un wax3 d3x0 hg d0x3 lmu2 d1x3
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 4 ζ h.so hk h.q.hv.2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un wax3 d4x0 hg d0x3 wax0 d1x3 wax1
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 10 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x3 wax0 d4x0 d1x3 wax1
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 10 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 wax3 hg d0x3 d0x0 d3x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 11 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x3 h.q.hi d0x0 d1x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 11 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 wax3 hg d0x3 d0x0 d1x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 12 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x3 d0x0 d3x0 d1x0
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 12 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 hg d0x0 d1x1 d1x0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 13 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x0 d1x1 d1x0 d0x2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 13 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 hg d0x0 d1x3 d1x0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 14 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x0 d1x3 d1x0 d0x2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 14 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 hg d0x0 d1x3 d1x0 d0x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk24 15 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 hg d0x0 d1x3 d1x0 d0x2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk35 15 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 wax3 cm lmu3 d0x2
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 0 ζ h.so hk h.q.hv.2 d3x0 g0x0 h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 wax3 cm lmu2 rv d0x2
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 1 ζ h.so hk h.q.hv.2 d4x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 wax3 hg d0x0 wax0 d0x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 0 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 wax3 hg d0x0 wax0 d4x0 d0x2
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 2 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x1 d1x1 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 1 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x1 d1x1 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 3 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x1 d1x3 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 2 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x1 d1x3 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 4 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 d0x1 d1x3 lmu3 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 3 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 d0x1 d1x3 lmu3 wax3
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 5 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 hg d1x0 d0x1 d0x0 d3x0 wax3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 4 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 d0x0 h.q.he.2 h.pay.pole.1 ut d1x2 hg d1x0 d0x1 h.q.hi wax3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 6 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg d1x0 d0x1 d0x0 wax3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 5 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg d1x0 d0x1 d0x0 d3x0 wax3
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 7 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x1 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 6 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x3 d1x1 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 8 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x3 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 7 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x3 d1x3 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 d0x3 d1x3 lmu3 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 d0x3 d1x3 lmu3 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 10 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 cm d0x3 lmu3 wax3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 11 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg d1x0 d0x3 d0x0 wax3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 9 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg d1x0 d0x3 d0x0 d3x0 wax3
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 7 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x1 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 6 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x3 d1x1 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 8 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 wax1 d0x3 d1x3 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 7 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 wax1 d0x3 d1x3 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d2x0 d0x3 d1x3 lmu3 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d2x0 d0x3 d1x3 lmu3 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 10 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 cm d0x3 lmu3 wax3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 12 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg d1x0 d0x3 d0x0 wax3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 10 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg d1x0 d0x3 d0x0 d3x0 wax3
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 13 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d0x2 d0x0 d1x1 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 11 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d0x2 d0x0 d1x1 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 14 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d0x2 d0x0 d1x3 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 12 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d0x2 d0x0 d1x3 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 15 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d0x2 d0x0 d1x3 d1x0 wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 13 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d0x2 d0x0 d1x3 d1x0 wax3
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 0 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 cm d0x2 lmu3 wax3
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 1 ζ h.so hk h.q.hv.2 d3x0 g0x0 h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 cm d0x2 lmu2 rv wax3
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 2 ζ h.so hk h.q.hv.2 d4x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg d0x2 d0x0 wax0 wax3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 14 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg d0x2 d0x0 wax0 d4x0 wax3
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 3 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x1 d1x1 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 15 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x1 d1x1 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 4 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x1 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 0 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x1 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 5 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x1 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 1 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x1 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 5 ζ hk h.q.hv.2 h.so h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 hg wax0 d0x1 d0x0 d3x0 wax2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 4 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 d0x0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax0 d0x1 h.q.hi wax2
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 6 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax0 d0x1 d0x0 wax2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 5 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax0 d0x1 d0x0 d3x0 wax2
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 6 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x3 d1x1 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 2 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x3 d1x1 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 7 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x3 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 3 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x3 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 8 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x3 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 4 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x3 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 10 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 cm d0x3 lmu3 wax2
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 11 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax0 d0x3 d0x0 wax2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 9 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax0 d0x3 d0x0 d3x0 wax2
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 6 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x3 d1x1 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 2 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x3 d1x1 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 7 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x3 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 3 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x3 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 8 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg wax0 d0x3 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 4 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg wax0 d0x3 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 10 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 cm d0x3 lmu3 wax2
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 12 ζ h.so hk h.q.hv.2 d3x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 hg wax0 d0x3 d0x0 wax2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 10 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 hg wax0 d0x3 d0x0 d3x0 wax2
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 13 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d0x2 wax0 d1x1 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 11 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d0x2 wax0 d1x1 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 14 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d0x2 wax0 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 12 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d0x2 wax0 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk36 15 ζ hk h.q.hv.2 h.so d2x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un hg d0x2 wax0 d1x3 d1x0 wax2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk25 13 ζ h.so hk h.q.hv.2 h.q.hi d2x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut hg d0x2 wax0 d1x3 d1x0 wax2
     ·rcases nu3 with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 0 ζ hk h.q.hv.2 h.so rv d2x0 g0x0 h.b0 h.q.he.2 av h.pay.pole.1 un d1x2 cm d0x2 lmu3 wax2
      ·rcases nu2 with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 1 ζ h.so hk h.q.hv.2 d3x0 g0x0 h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 cm d0x2 lmu2 rv wax2
       ·rcases nu with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 1 ζ h.so hk h.q.hv.2 d4x0 g0x0 h.b0 av h.q.he.2 h.pay.pole.1 un d1x2 cm d0x2 lmu rv wax2
        ·rcases nearDiv53 nuq3 with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 5 ζ h.so hk h.q.hv.2 h.q.hi d2x0 g0x0 h.b0 h.q.he.2 h.pay.pole.1 ut d1x2 cm d0x2 wax0 d5x0 wax2
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 12 ζ re d6x0 hk g0x0 h.q.hK rv h.pay.pole.1 ut d1x2 cm d0x2 wax0 wax2
          ·have vr:=hv d6x0
           rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 6 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 h.pay.pole.1 ut d1x2 cm d0x2 wax0 d7x0 d3x0 wax2
           ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 7 ζ h.so h.q.hv.2 g0x0 h.b0 h.q.hi h.q.he.2 h.pay.pole.1 ut d1x2 cm d0x2 wax0 d8x0 d4x0 hk wax2
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d9x0)
             ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 13 ζ d9x0 ie h.q.hi g0x0 h.b0 h.so h.pay.pole.1 ut d1x2 cm d0x2 wax0 hk h.q.he.2 wax2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,eSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 0 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm h.pay.pole.1 un y2 hL y lmu3 d2x0 y3 d1x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 1 ζ cm hk h.q.hv.2 d2x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y rv lmu3 y2 av y3 d1x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 2 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y2 lmu3 rv y av y3 d2x0 g0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 3 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y2 rv y d2x0 av y3 lmu3 g0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 4 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un lmu2 y y2 d2x0 av y3 lmu3 g0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 5 ζ cm hk h.q.hv.2 d1x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y rv lmu2 y2 av y3 d2x0 g0x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 lp7463d95dbdk40 6 ζ cm hk h.q.hv.2 d2x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y2 lmu rv y av y3 d1x0 g0x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp7463d95dbdk0 0 d3x0 g0x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 3 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.b0 d3x1 h.pay.pole.1 ut y2 rv y lmu3 d2x0 y3 d1x0 g0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 4 ζ h.so d3x1 h.q.hv.2 h.q.hi d0x0 hk h.b0 h.q.he.2 h.pay.pole.1 ut y2 rv y lmu3 d2x0 y3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 5 ζ h.so hk h.q.hv.2 h.q.hi d3x1 d0x0 h.b0 h.q.he.2 h.pay.pole.1 ut y2 rv y lmu3 d2x0 y3 d1x0 d3x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,eSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 8 ζ high.eq h.so av h.q.hv.2 un h.q.hc h.b0 h.pay.pole.1 hg la wax1 wax2 d0x2 d1x2 wax0
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp7463d95dbdk11 0 d4x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
        ·rcases step53 r (28) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp7463d95dbdk11 1 h.q.hv.1 high.eq d4x0 h.q.ha ie h.so hg d5x0 h.b0 wax0)
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lp7463d95dbdk8 2 d7x0 h.q.hv.1 h.so d6x0 d5x0 h.b0 wax0)
           ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 9 ζ h.q.hv.2 h.so d7x0 av d4x0 g0x0 d8x0 cm ie h.b0 h.q.hL wax1 d0x1 high.eq d1x1 wax0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 10 ζ h.q.hv.2 d7x0 h.pay.pole.1 cm d5x0 g0x0 d4x0 high.eq ut h.q.hL wax1 d0x1 d8x0 d1x1 wax0
            ·exact False.elim (FQ.f9 lp7463d95dbdk11 2 h.q.hv.1 high.eq h.q.he.2 d8x1 h.q.hv.2 h.b0 h.so hg d2x0 wax0)
            ·exact False.elim (FQ.f9 lp7463d95dbdk11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 d8x2 hg d2x0 wax0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 11 ζ h.q.hi h.q.hc h.pay.pole.1 d4x0 la h.b0 d3x0 d6x0 wax0 high.eq ut h.q.hL wax1 d0x1 d1x1 d5x0
       ·exact False.elim (FQ.f6 lp7463d95dbdk8 4 high.eq d3x1 d3x3 d2x0 hg h.q.he.2 wax0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 14 ζ d2x0 h.q.he.1 wax0 g0x0 h.b0 d3x0 h.pay.pole.1 ut h.q.hL wax1 d0x1 h.so d1x1 cm
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 12 ζ d3x0 ie high.eq h.q.hi d2x0 g0x0 wax0 h.pay.pole.1 ut h.q.hL wax1 d0x1 d3x1 d1x1 cm
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 13 ζ av high.eq h.b0 h.so h.q.hv.2 h.q.hc h.q.he.2 hg h.pay.pole.1 un wax1 wax3 d0x3 d1x3 wax0
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp7463d95dbdk11 5 h.q.hv.2 h.q.hv.1 d4x0 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
        ·rcases step53 k (20) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk17 15 ζ ie h.q.hv.1 d5x0 h.b0 g0x0 h.so cm d4x0 h.pay.pole.1 ut h.q.hL wax2 d0x2 d1x2 wax0
         ·rcases step53 r (22) with d6x0|d6x0
          ·exact False.elim (FQ.f5 lp7463d95dbdk7 2 hg high.eq d5x0 h.q.ha d6x0 wax0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 0 ζ h.so d6x0 g0x0 h.b0 d3x0 cm d4x0 h.pay.pole.1 ut h.q.hL wax2 d0x2 d1x2 wax0
       ·exact False.elim (FQ.f6 lp7463d95dbdk8 6 d2x0 d3x1 high.eq d3x3 h.q.he.2 hg wax0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 1 ζ d2x0 h.so h.q.hi h.q.hv.2 g0x0 h.b0 ie cm h.pay.pole.1 ut h.q.hL wax2 d0x2 d1x2 wax0
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 14 ζ h.q.he.2 ut lm d2x0 g0x0 high.eq cm high.w2 h.pay.pole.1 wax1 wax2 d0x2 d1x2 wax0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk26 15 ζ d2x0 h.q.hi high.eq g0x0 h.q.he.2 cm high.w2 h.pay.pole.1 ut wax1 wax2 d0x2 d2x1 d1x2 wax0
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 5 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 6 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 8 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 13 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 1 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 4 d0x0 wax0)
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 0 ζ ut lm d2x0 g0x0 high.eq cm high.w2 h.pay.pole.1 h.q.he.2 h.q.hL y7 d0x1 d1x1 wax0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 1 ζ d2x0 h.q.hi high.eq g0x0 h.q.he.2 cm high.w2 h.pay.pole.1 ut h.q.hL y7 d0x1 d2x1 d1x1 wax0
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 2 ζ ge8 h.q.he.2 h.q.hv.2 h.q.hi g0x0 cm high.w2 h.pay.pole.1 ut h.q.hL wax1 d0x1 high.w5 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 2 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hL y y2 y3 g0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 3 ζ h.so av g0x1 high.eq h.q.hv.2 h.b0 g0x0 h.q.he.2 h.pay.pole.1 un d0x1 y y2 y3 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 4 ζ g0x1 h.q.hv.2 g0x0 h.q.ha lm d1x0 ie d2x0 high.eq h.q.hL y y2 av y3 d0x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp7463d95dbdk8 7 h.q.he.2 h.q.hv.2 h.q.ha d3x0 g0x0 lm h.q.hv.1)
      ·rcases step53 r (42) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp7463d95dbdk7 3 high.eq d2x1 h.q.ha d3x0 d4x0 g0x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 5 ζ high.eq d4x0 g0x1 d2x1 d1x0 g0x0 h.q.hi lm h.pay.pole.1 ut h.q.hL y y2 y3 d0x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 6 ζ g0x1 high.eq g0x0 h.q.ha lm d3x0 d1x0 d2x1 h.pay.pole.1 ut h.q.hL y y2 y3 d0x0
      ·exact False.elim (FQ.f3 lp7463d95dbdk6 0 d3x0 d1x0 h.q.he.2 d2x1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 7 ζ d1x0 g0x0 h.q.hv.2 ie lm g0x1 high.eq h.pay.pole.1 ut h.q.hL y y2 d2x1 y3 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 8 ζ g0x1 high.eq g0x0 lm h.q.he.2 ie d2x1 d1x0 h.pay.pole.1 ut h.q.hL y y2 y3 d0x0
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (FQ.f1 lp7463d95dbdk0 1 d2x0 d1x4)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exact False.elim (FQ.f7 lp7463d95dbdk9 1 d1x0 h.q.he.2 high.w2 h.q.hv.2 d3x0 high.eq d1x1 g0x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 9 ζ high.eq h.q.hv.2 g0x1 g0x0 d3x0 h.q.hi ie h.pay.pole.1 ut h.q.hL y y2 d1x1 y3 d0x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 8 d2x2 high.w2 d1x0 h.q.he.2 h.q.hi d1x1)
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 9 d1x0 d2x1 ie high.w2 d1x1)
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 10 ie d2x1 d1x0 high.w2 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 10 ζ av g0x1 h.q.hv.2 d0x0 high.eq h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hL y y2 y3 g0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 11 h.q.he.2 h.q.hv.2 d2x0 h.q.ha lm g0x0 h.q.hv.1)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 3 ζ g0x0 h.so d1x0 d2x0 h.b0 cm h.q.he.1 h.pay.pole.1 ut d0x1 y y2 y3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exact False.elim (FQ.f7 lp7463d95dbdk9 2 d2x0 h.q.hv.2 d1x1 high.eq d1x0 h.q.he.2 g0x0 high.w2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 11 ζ d2x0 g0x1 h.q.hv.2 high.eq g0x0 ie h.q.hi h.pay.pole.1 ut d0x1 y y2 d1x1 y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 4 ζ d0x0 g0x0 h.q.hi h.q.hv.2 h.q.he.2 cm high.w2 h.pay.pole.1 ut h.q.hL y y2 high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,eSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 12 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hL y y2 y3 g0x0
theorem trialCases73jpsid:JRules72 .d .psi 32 ⟨1322042689929920,1322042689929920,-3530971889092288,862501468938392,902984475607752,-1765485944546144,-459541220991528,0,33260487484900,1476605098510944,0,3615715214430502912,-547689866076844,0,55171435767067,0,16981771367392⟩ 27213778234695 5442755646939:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3,d1x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x3,d1x4]
   ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4,d1x3]
    ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3,d0x4,d1x4]
  ·rcases (Narrow73.zero1 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x2,z0x0]
   ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,d1x1,z0x0]
    ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,d1x2,z0x0]
  ·rcases (Narrow73.zero2 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
  ·rcases (Narrow73.zero3 mix z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1⟩
    ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,d1x1,z0x0]
  ·rcases (Narrow73.zero4 mix z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases cashZ with d2x0|d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp7463d95dbdk8 0 d3x0 h.q.hv.1 kwz ez z0x0)
      ·linarith only[h.so,kz,d3x0,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
     ·exact False.elim (FQ.f3 lp7463d95dbdk6 1 d0x0 d2x0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk6 2 d0x0 d2x0)
     ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,z0x0,d2x1]
     ·exact False.elim (FQ.f3 lp7463d95dbdk6 3 d2x0 z0x0)
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d0x0 d1x0)
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·linarith only[h.so,kz,kwz,ez,h.q.hc,h.b0,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,d1x2,z0x0]
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d0x0 d1x0)
   ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d1x0 d0x0)
    ·exact False.elim (FQ.f3 lp7463d95dbdk5 14 d1x0 d0x0)
    ·linarith only[ez,kwz,h.q.he.2,h.q.hc,h.q.hi,kz,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,d1x1,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hi,d1x0,h.q.he.2,h.q.hK,h.so,h.q.hc,h.b0,h.q.hv.2,h.pay.pole.1,ut,h.q.hL,z0x1,d0x1,jetCost,hg]
    ·linarith only[z0x0,d1x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x1,jetCost,hg]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,hg]
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 2 z0x0 d0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 3 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 4 z0x0 d0x0)
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,hg]
    ·rcases step53 r (36) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 r (34) with d4x0|d4x0
       ·exact False.elim (FQ.f8 lp7463d95dbdk10 4 h.so z0x0 h.q.ha h.q.hv.2 h.b0 d4x0 d1x0 h.q.hv.1 hg)
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·rcases step53 k (14) with d7x0|d7x0
          ·exact False.elim (FQ.f6 lp7463d95dbdk8 12 z0x0 d6x0 d4x0 h.so h.b0 h.q.hv.1 d7x0)
          ·linarith only[cm,z0x0,h.q.he.2,h.q.hi,d3x0,d5x0,av,d1x0,h.pay.pole.1,h.q.ha,h.q.hL,z0x1,d0x2,jetCost,d7x0]
         ·rcases step53 k (13) with d7x0|d7x0
          ·exact False.elim (FQ.f6 lp7463d95dbdk8 13 h.q.hv.2 z0x0 d7x0 h.so h.b0 h.q.hv.1 d4x0)
          ·linarith only[cm,h.q.he.2,z0x0,d6x0,ut,d5x0,d7x0,h.pay.pole.1,d3x0,h.q.hL,z0x1,d0x2,jetCost,d4x0]
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 4 gr d2x0 d5x0)
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 5 gr d2x0 d5x0)
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 6 gr d2x0 d5x0)
      ·exact False.elim (FQ.f5 lp7463d95dbdk7 4 d3x3 z0x0 d2x0 d3x1 d1x0 hg)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,z0x0,d4x0,h.so,d3x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost,d2x0]
       ·rcases step53 k (16) with d5x0|d5x0
        ·exact False.elim (FQ.f3 lp7463d95dbdk6 4 z0x0 d5x0 d4x3 d2x0)
        ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d2x0,d3x0,d5x0,h.pay.pole.1,ut,h.q.hL,z0x1,d0x2,jetCost]
      ·linarith only[av,z0x0,d3x1,d1x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,d3x0]
      ·linarith only[d3x1,h.q.hv.2,h.so,d1x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,d3x0]
      ·linarith only[z0x0,h.q.hv.2,h.so,d3x1,d1x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d0x2,jetCost,d3x0]
   ·exact False.elim (FQ.f3 lp7463d95dbdk2 8 z0x0 d0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk2 12 z0x0 d0x0)
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 5 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 6 d0x1 z0x0)
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d1x0,h.q.he.2,h.q.hi,h.q.hc,h.b0,hg,h.q.hv.2,h.pay.pole.1,ut,d0x1,z0x2,d0x2,jetCost,z0x0]
    ·rcases step53 r (33) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[d1x0,ie,cm,ef,h.so,h.b0,d3x0,her,z0x0,ut,h.pay.pole.1,d0x1,z0x2,d0x2,jetCost,h.q.ha]
      ·exact False.elim (FQ.f5 lp7463d95dbdk7 0 d3x3 d1x0 d3x1 d0x0 hg d2x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·linarith only[cm,h.so,d4x0,d3x0,h.b0,d2x0,h.pay.pole.1,ut,d0x1,z0x2,d0x2,ef,jetCost,z0x0]
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 1 d5x0 h.q.he.2 d2x0)
        ·linarith only[h.q.he.2,cm,ie,h.q.hi,h.so,d3x0,h.b0,d5x0,h.pay.pole.1,ut,d0x1,z0x2,d0x2,jetCost,z0x0]
      ·linarith only[d3x0,h.so,av,d3x1,h.q.hv.2,h.b0,h.q.he.2,d1x0,h.pay.pole.1,un,d0x1,z0x2,d0x2,jetCost,d0x0]
      ·linarith only[d1x0,d3x1,h.q.hv.2,d0x0,h.so,h.b0,av,h.q.he.2,h.pay.pole.1,un,d0x1,z0x2,d0x2,jetCost,d3x0]
      ·linarith only[av,d0x0,h.q.he.2,d3x1,d1x0,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,d0x1,z0x2,d0x2,jetCost,d3x0]
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x1,jetCost,d0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 7 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 8 d0x1 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 9 d0x0 z0x0)
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,d0x1,jetCost,z0x0]
  ·rcases costs53 mix hp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 10 d0x0 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 11 d0x1 z0x0)
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 z0x0)
   ·linarith only[hw,ef,ie,h.q.he.2,gr,h.b0,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,d0x1,jetCost,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x0,wax1,d0x1,hg,lmu3,d1x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x0,wax1,d0x1,hg,lmu3,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d1x0,wax1,d0x1,hg,d1x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d1x0,wax1,d0x1,hg,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x1,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x1,d0x0,hg,d1x1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x1,d0x0,hg,d3x0,d1x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x1,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x1,h.q.hi,hg,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x1,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x1,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax1,d0x3,hg,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax1,d0x3,hg,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d1x0,wax1,d0x3,hg,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d1x0,wax1,d0x3,hg,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x3,d0x0,hg,d0x1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x3,d0x0,hg,d3x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,h.q.hi,hg,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x3,hg,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x3,hg,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,d1x0,d0x1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x3,hg,d1x0,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x3,lmu2,hg]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d4x0,wax1,d0x3,wax0,hg,d0x1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x3,wax0,d4x0,hg,d0x1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d3x0,d1x0]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,wax0,hg,d4x0,d1x0]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,h.q.hi,d4x0,hg,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,d0x0,hg,d1x0]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x3,wax0,hg,d1x0]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x3,wax0,d4x0,hg,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,d4x0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,h.q.hi,hg,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,hg,d4x0,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,h.q.hi,d4x0,hg,d0x2]
      ·rcases nu2 with d3x0|d3x0
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,d4x0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,wax0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,h.q.hi,hg,d4x0,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax1,d0x0,wax0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax1,d0x0,wax0,d4x0,hg,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x1,d0x1,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x1,d0x1,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,d1x3,d0x1,hg,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,d1x3,d0x1,hg,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x1,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,d1x3,d0x1,d0x0,hg,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x1,d0x0,hg,d3x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,d0x1,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x1,h.q.hi,hg,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x1,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x1,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x1,d0x3,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x1,d0x3,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x0,d1x3,d0x3,hg,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x0,d1x3,d0x3,hg,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,d1x3,d0x3,d0x0,hg,wax1]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x3,d0x0,hg,d3x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,h.q.hi,hg,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x1,d0x3,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d2x0,d1x1,d0x3,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x3,hg,d1x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d2x0,d1x3,d0x3,hg,d1x0,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d2x0,d1x3,d0x3,hg,lmu3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d3x0,d1x3,d0x3,lmu2,hg]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d4x0,d1x3,d0x3,wax0,hg,wax1]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x3,wax0,d4x0,hg,wax1]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,h.q.hi,hg,d0x0,d1x0]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x3,d0x0,hg,d1x0]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x3,d0x0,hg,d3x0,d1x0]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x1,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x1,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x3,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x3,d0x0,hg,d1x0,d0x2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x3,d0x0,hg,d1x0,d0x2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,d1x2,cm,lmu3,d0x2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,wax3,d1x2,lmu2,cm,d0x2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,d1x2,d0x0,wax0,hg,d0x2]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,d1x2,d0x0,wax0,d4x0,hg,d0x2]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x1,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x1,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x1,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x1,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,d0x1,hg,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x3,d3x0,wax1,d0x1,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax1,d0x1,d0x0,hg,d3x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d1x0,d0x1,d0x0,hg,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x1,h.q.hi,hg,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d1x0,d0x1,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x1,d0x0,hg,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,d0x3,hg,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,d0x3,hg,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,h.q.hi,hg,d0x0,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,wax1,d0x3,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d1x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d2x0,d0x3,hg,lmu3,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d2x0,d0x3,hg,lmu3,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,h.q.hi,hg,d0x0,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d1x0,d0x3,d0x0,hg,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d1x0,d0x3,d0x0,hg,d3x0,wax3]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d0x2,d0x0,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d0x2,d0x0,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,d0x0,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,d0x0,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,d0x0,hg,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,d0x0,hg,d1x0,wax3]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d0x2,cm,lmu3,wax3]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d1x2,d0x2,lmu2,cm,wax3]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,d0x2,d0x0,wax0,hg,wax3]
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,d0x0,wax0,d4x0,hg,wax3]
   ·rcases eqn2 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax0,d0x1,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax0,d0x1,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x1,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x1,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x1,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x1,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax0,d0x1,d0x0,hg,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,d0x0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x1,h.q.hi,hg,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax0,d0x1,d0x0,hg,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x1,d0x0,hg,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,h.q.hi,hg,d0x0,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,wax0,d0x3,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,wax0,d0x3,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,h.q.hi,hg,d0x0,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,d1x2,wax0,d0x3,d0x0,hg,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,wax0,d0x3,d0x0,hg,d3x0,wax2]
    ·rcases eqn3 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2⟩
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x1,d0x2,wax0,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x1,d0x2,wax0,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,wax0,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,wax0,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d2x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x3,d0x2,wax0,hg,d1x0,wax2]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x3,d0x2,wax0,hg,d1x0,wax2]
     ·rcases nu3 with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,rv,d2x0,g0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,d1x2,d0x2,cm,lmu3,wax2]
      ·rcases nu2 with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.hv.2,d3x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d1x2,d0x2,lmu2,cm,wax2]
       ·rcases nu with d4x0|d4x0
        ·linarith only[h.so,hk,h.q.hv.2,d4x0,g0x0,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,d1x2,d0x2,lmu,cm,wax2]
        ·rcases nearDiv53 nuq3 with d5x0|⟨d5x0,d5x1⟩
         ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,wax0,d5x0,cm,wax2]
         ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
          ·linarith only[re,d6x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,d1x2,d0x2,wax0,cm,wax2]
          ·have vr:=hv d6x0
           rcases nearDiv53 nuq2 with d7x0|⟨d7x0,d7x1⟩
           ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,wax0,d7x0,cm,d3x0,wax2]
           ·rcases nearDiv53 nuq with d8x0|⟨d8x0,d8x1⟩
            ·linarith only[h.so,h.q.hv.2,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,d1x2,d0x2,wax0,d8x0,d4x0,cm,hk,wax2]
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d9x0)
             ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,d1x2,d0x2,wax0,hk,h.q.he.2,cm,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y2,y,hL,lmu3,d2x0,y3,d1x0,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d2x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu3,y2,av,y3,d1x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,lmu3,rv,y,av,y3,d2x0,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,rv,y,d2x0,av,y3,lmu3,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu2,y,y2,d2x0,av,y3,lmu3,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu2,y2,av,y3,d2x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d2x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y2,lmu,rv,y,av,y3,d1x0,g0x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,cm,h.pay.pole.1,ut,y2,rv,y,lmu3,d2x0,y3,d1x0,g0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 r (31) with d3x0|d3x0
       ·exact False.elim (FQ.f8 lp7463d95dbdk10 2 h.so high.eq h.q.hv.1 h.q.ha h.b0 hg d3x0 h.q.hv.2 wax0)
       ·rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 3 d4x0 h.q.he.2 d3x0)
        ·exact False.elim (FQ.f7 lp7463d95dbdk9 0 h.q.hv.1 h.so ie h.b0 d4x0 hw h.q.hv.2 wax0)
      ·exact False.elim (FQ.f5 lp7463d95dbdk7 1 d2x3 high.eq d2x1 hg hw wax0)
   ·rcases (Narrow73.main3 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp7463d95dbdk11 0 d4x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
        ·rcases step53 r (28) with d5x0|d5x0
         ·exact False.elim (FQ.f9 lp7463d95dbdk11 1 h.q.hv.1 high.eq d4x0 h.q.ha ie h.so hg d5x0 h.b0 wax0)
         ·rcases step53 k (17) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact False.elim (FQ.f6 lp7463d95dbdk8 2 d7x0 h.q.hv.1 h.so d6x0 d5x0 h.b0 wax0)
           ·rcases h.highCash64 high with ⟨d8x0,d8x1⟩|d8x0|⟨d8x0,d8x1,d8x2,d8x3⟩|⟨d8x0,d8x1,d8x2,d8x3⟩
            ·linarith only[h.q.hv.2,h.so,d7x0,av,d4x0,g0x0,d8x0,cm,ie,h.b0,h.q.hL,wax1,d0x1,high.eq,wax0,d1x1]
            ·linarith only[h.q.hv.2,d7x0,h.pay.pole.1,cm,d5x0,g0x0,d4x0,high.eq,ut,h.q.hL,wax1,d0x1,d8x0,wax0,d1x1]
            ·exact False.elim (FQ.f9 lp7463d95dbdk11 2 h.q.hv.1 high.eq h.q.he.2 d8x1 h.q.hv.2 h.b0 h.so hg d2x0 wax0)
            ·exact False.elim (FQ.f9 lp7463d95dbdk11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 d8x2 hg d2x0 wax0)
          ·linarith only[h.q.hi,h.q.hc,h.pay.pole.1,h.q.he.2,la,h.b0,d3x0,d6x0,wax0,high.eq,ut,h.q.hL,wax1,d0x1,d5x0,d1x1]
       ·exact False.elim (FQ.f6 lp7463d95dbdk8 4 high.eq d3x1 d3x3 d2x0 hg h.q.he.2 wax0)
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·linarith only[d2x0,h.q.he.1,wax0,g0x0,h.b0,d3x0,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,h.so,cm,d1x1]
       ·linarith only[d3x0,ie,high.eq,h.q.hi,d2x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,d3x1,cm,d1x1]
   ·rcases (Narrow73.main4 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,d1x3⟩
     ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,d1x3,h.pay.pole.1,un,wax1,wax3,d0x3,hg,wax0]
   ·rcases (Narrow73.main5 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp7463d95dbdk11 5 h.q.hv.2 h.q.hv.1 d4x0 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
        ·rcases step53 k (20) with d5x0|d5x0
         ·linarith only[ie,h.q.hv.1,d5x0,h.b0,g0x0,h.so,cm,d4x0,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
         ·rcases step53 r (22) with d6x0|d6x0
          ·exact False.elim (FQ.f5 lp7463d95dbdk7 2 hg high.eq d5x0 h.q.ha d6x0 wax0)
          ·linarith only[h.so,d6x0,g0x0,h.b0,d3x0,cm,d4x0,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
       ·exact False.elim (FQ.f6 lp7463d95dbdk8 6 d2x0 d3x1 high.eq d3x3 h.q.he.2 hg wax0)
      ·linarith only[d2x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,d0x2,d1x2,wax0]
   ·rcases (Narrow73.main6 extra wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,_⟩
    ·rcases (Narrow73.main6 extraJ wax0 (by decide)) with ⟨d1x0,d1x1,d1x2,_⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.mains60 high with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[d2x0,h.q.he.1,h.q.ha,lm,g0x0,ie,high.eq,d3x0,cm,wax1,wax2,d0x2,av,d1x2,wax0]
       ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
        ·linarith only[av,h.q.hv.2,d3x1,d4x0,lm,h.q.hc,hg,h.q.he.2,h.pay.pole.1,un,wax1,wax2,d0x2,d1x2,wax0]
        ·linarith only[high.eq,h.q.he.1,d2x0,d4x0,g0x0,cm,h.q.hi,h.pay.pole.1,ut,wax1,wax2,d0x2,d3x1,d1x2,wax0]
       ·linarith only[high.eq,cm,h.q.ha,g0x0,h.q.he.2,d3x1,lm,h.pay.pole.1,ut,wax1,wax2,d0x2,d2x0,d1x2,wax0]
       ·linarith only[h.q.hi,d3x1,high.eq,ie,g0x0,lm,cm,d2x0,h.pay.pole.1,ut,wax1,wax2,d0x2,d1x2,wax0]
       ·linarith only[h.q.hi,cm,d2x0,high.eq,g0x0,ie,d3x1,lm,h.pay.pole.1,ut,wax1,wax2,d0x2,d1x2,wax0]
      ·linarith only[d2x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,wax1,wax2,d0x2,d2x1,d1x2,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extra with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 5 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 6 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 8 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 13 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 1 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 4 d0x0 wax0)
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·linarith only[h.q.hi,lm,high.eq,ie,g0x0,d2x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,d0x1,d1x1,wax0]
       ·linarith only[d2x0,h.q.hi,high.eq,g0x0,h.q.he.2,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,d0x1,d2x1,d1x1,wax0]
    ·rcases (Narrow73.main7 extra wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d1x0,d1x1⟩
      ·linarith only[ge8,ie,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,d0x1,high.w5,d1x1]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[av,high.eq,h.q.hv.2,g0x1,d0x0,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
   ·linarith only[h.so,av,g0x1,high.eq,h.q.hv.2,h.b0,g0x0,h.q.he.2,h.pay.pole.1,un,d0x1,y,y2,y3,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[d0x0,ie,lm,g0x1,high.eq,d1x0,av,g0x0,h.q.he.1,h.pay.pole.1,un,h.q.hL,y,y2,y3]
    ·linarith only[d0x0,h.q.hi,g0x1,high.eq,h.q.he.2,g0x0,high.w2,h.pay.pole.1,ut,h.q.hL,y,y2,d1x1,y3,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[av,g0x1,h.q.hv.2,d0x0,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[g0x0,lm,d1x0,h.q.ha,high.eq,h.q.he.1,ie,cm,h.pay.pole.1,ut,d0x1,y,y2,y3,d0x0]
    ·linarith only[d1x0,g0x0,h.q.hi,high.eq,high.w2,h.q.he.2,cm,h.pay.pole.1,ut,d0x1,y,y2,d1x1,y3,d0x0]
   ·linarith only[d0x0,g0x0,h.q.hi,h.q.hv.2,ie,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y,y2,high.w5,y3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,y2,y3,g0x0]
private theorem geFartrialCases73jpsiz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jpsiz:JRules72 .z .psi 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3]
  ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lp7463d95dbdk8 0 d0x0 h.q.hv.1 kwz ez z0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,kz,d0x0,ez,h.q.hc,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,z0x0]
    ·linarith only[ut,d1x1,d1x0,h.q.hc,h.q.hi,h.pay.pole.1,ez,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFartrialCases73jpsiz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,z0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
   ·rcases step53 r (36) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (34) with d3x0|d3x0
      ·exact False.elim (FQ.f8 lp7463d95dbdk10 4 h.so z0x0 h.q.ha h.q.hv.2 h.b0 d3x0 d0x0 h.q.hv.1 hg)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (14) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 12 z0x0 d5x0 d3x0 h.so h.b0 h.q.hv.1 d6x0)
         ·linarith only[cm,z0x0,h.q.he.2,h.q.hi,d2x0,h.q.hc,av,d0x0,h.pay.pole.1,h.q.ha,h.q.hL,z0x1,d6x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 13 h.q.hv.2 z0x0 d6x0 h.so h.b0 h.q.hv.1 d3x0)
         ·linarith only[cm,h.q.he.2,z0x0,d5x0,ut,d4x0,d6x0,h.pay.pole.1,d2x0,h.q.hL,z0x1,d3x0]
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 4 gr d1x0 d4x0)
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 5 gr d1x0 d4x0)
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 6 gr d1x0 d4x0)
     ·exact False.elim (FQ.f5 lp7463d95dbdk7 4 d2x3 z0x0 d1x0 d2x1 d0x0 hg)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[cm,z0x0,d3x0,h.so,d2x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0]
      ·rcases step53 k (16) with d4x0|d4x0
       ·exact False.elim (FQ.f3 lp7463d95dbdk6 4 z0x0 d4x0 d3x3 d1x0)
       ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d1x0,d2x0,d4x0,h.pay.pole.1,ut,h.q.hL,z0x1]
     ·linarith only[av,z0x0,d2x1,d0x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.hv.2,h.so,d0x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.hv.2,h.so,d2x1,d0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 6 d0x0 z0x0)
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨R,nu2,lmu2,xmu2,nuq2,rest2,eqn2⟩:=mix
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn2 g0x0
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax0,wax1,lmu3,d2x0,hg]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,lmu,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,lmu2,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,h.q.hi,d2x0,hg]
      ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,lmu2,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,d2x0,hg]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,d2x0,h.q.hi,hg]
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,d2x0,hg]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d0x0,d2x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,h.q.hi,hg]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,lmu3,d2x0,hg]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,wax0,hg,d2x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,wax1]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,d2x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,d2x0,wax1]
    ·rcases nu2 with d1x0|d1x0
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,d2x0,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,d2x0,wax1]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,wax1]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,d2x0,wax1]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,lmu3,wax3]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,rv,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d1x0,lmu2,wax3]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,wax0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d2x0,lmu,wax3]
      ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
       ·linarith only[h.so,hk,h.q.he.2,lmu3,wax0,h.q.hc,h.b0,d3x0,h.pay.pole.1,ut,hg,d0x0,h.q.hv.2,d2x0,wax3]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.b0,ie,h.pay.pole.1,ut,cm,wax1,d3x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,lmu3,wax2]
    ·rcases nu2 with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,hg,lmu2,wax2]
     ·rcases nu with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.hv.2,d2x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,hg,lmu,wax2]
      ·rcases eqn2 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2⟩
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d3x0,d1x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d3x0,d1x0,wax2]
       ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,hg,wax0,d3x0,d1x0,wax2]
       ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d4x0,wax2]
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases jlz with d6x0|⟨d6x0,d6x1⟩|d6x0
          ·exact False.elim (FQ.f1 lp7463d95dbdk0 2 d6x0 wax0)
          ·exact False.elim (FQ.f1 lp7463d95dbdk0 3 wax0 d6x1)
          ·linarith only[re,d5x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,cm,d6x0,wax2]
         ·have vr:=hv d5x0
          rcases nearDiv53 nuq2 with d6x0|⟨d6x0,d6x1⟩
          ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d6x0,d1x0,wax2]
          ·rcases nearDiv53 nuq with d7x0|⟨d7x0,d7x1⟩
           ·linarith only[h.so,h.q.hv.2,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d7x0,d2x0,hk,wax2]
           ·rcases jlz with d8x0|⟨d8x0,d8x1⟩|d8x0
            ·exact False.elim (FQ.f1 lp7463d95dbdk0 2 d8x0 wax0)
            ·exact False.elim (FQ.f1 lp7463d95dbdk0 4 d8x1 wax0)
            ·rcases splitGap53 h.q.hp (by decide) (0) with d9x0|d9x0
             ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d9x0)
             ·linarith only[d9x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,cm,d8x0,hk,h.q.he.2,wax2]
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,hL,lmu3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,av,lmu3,g0x0]
   ·rcases nu2 with d1x0|d1x0
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu2,y,d2x0,av,lmu3,g0x0]
     ·linarith only[cm,hk,h.q.hv.2,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,lmu2,av,d2x0,g0x0]
    ·rcases nu with d2x0|d2x0
     ·linarith only[cm,hk,h.q.hv.2,d0x0,d2x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu,y,lmu3,av,g0x0]
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact False.elim (FQ.f1 lp7463d95dbdk0 0 d3x0 g0x0)
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d3x1,h.pay.pole.1,ut,rv,y,lmu3,d2x0,g0x0]
      ·rcases nearDiv53 nuq3 with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,d4x0,y,lmu3,d2x0,d3x0]
       ·rcases nearDiv53 nuq2 with d5x0|⟨d5x0,d5x1⟩
        ·linarith only[h.so,d4x0,h.q.hv.2,h.q.hi,d3x1,h.b0,h.q.he.2,h.pay.pole.1,ut,hk,d5x0,y,d2x0,d1x0,d3x0]
        ·rcases nearDiv53 nuq with d6x0|⟨d6x0,d6x1⟩
         ·linarith only[h.so,d4x0,h.q.hv.2,h.q.hi,h.b0,h.q.he.2,h.pay.pole.1,ut,hk,d6x0,d3x1,y,d2x0,d3x0]
         ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
          ·linarith only[d4x0,re,d7x0,h.q.hK,rv,h.pay.pole.1,ut,d3x1,y,hk,d6x1,d3x0]
          ·have vr:=hv d7x0
           rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d8x0)
           ·linarith only[d4x0,d8x0,ie,h.q.hi,h.b0,h.so,h.pay.pole.1,ut,hk,d3x1,y,h.q.he.2,d6x1,d3x0]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d3x1,d0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,rv,y,lmu3,d2x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp7463d95dbdk11 0 d2x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
      ·rcases step53 r (28) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 1 h.q.hv.1 high.eq d2x0 h.q.ha ie h.so hg d3x0 h.b0 wax0)
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 2 d5x0 h.q.hv.1 h.so d4x0 d3x0 h.b0 wax0)
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[h.q.hv.2,h.so,d5x0,av,d2x0,g0x0,d6x0,cm,ie,h.b0,h.q.hL,wax1,high.eq,wax0]
          ·linarith only[h.q.hv.2,d5x0,h.pay.pole.1,cm,d3x0,g0x0,d2x0,high.eq,ut,h.q.hL,wax1,d6x0,wax0]
          ·exact False.elim (FQ.f9 lp7463d95dbdk11 2 h.q.hv.1 high.eq h.q.he.2 d6x1 h.q.hv.2 h.b0 h.so hg d0x0 wax0)
          ·exact False.elim (FQ.f9 lp7463d95dbdk11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 d6x2 hg d0x0 wax0)
        ·linarith only[cm,d2x0,h.pay.pole.1,la,g0x0,h.b0,d1x0,d4x0,wax0,high.eq,ut,h.q.hL,wax1,d3x0]
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 4 high.eq d1x1 d1x3 d0x0 hg h.q.he.2 wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,h.q.he.1,wax0,g0x0,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,wax1,h.so,cm]
     ·linarith only[d1x0,ie,high.eq,h.q.hi,d0x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d1x1,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp7463d95dbdk11 5 h.q.hv.2 h.q.hv.1 d2x0 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
      ·rcases step53 k (20) with d3x0|d3x0
       ·linarith only[ie,h.q.hv.1,d3x0,h.b0,g0x0,h.so,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
       ·rcases step53 r (22) with d4x0|d4x0
        ·exact False.elim (FQ.f5 lp7463d95dbdk7 2 hg high.eq d3x0 h.q.ha d4x0 wax0)
        ·linarith only[wax0,h.so,d4x0,g0x0,h.b0,d1x0,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2]
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 6 d0x0 d1x1 high.eq d1x3 h.q.he.2 hg wax0)
    ·linarith only[d0x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
   ·linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,wax1,wax2,high.w5,wax0]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
theorem trialCases73jskipd:JRules72 .d .skip 32 ⟨256862656,256862656,-610997440,164655944,140842776,-305498720,-92206712,0,12922858,280886656,0,625661378560,-81962416,0,5533356,10827372,2674198⟩ 0 1639547:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,dSpec] at jetCost
  have cashZ : 0<z ∨ 4*(k-r+w)≤ -3*32 ∨ (4*(k-r+w)= -2*32 ∧ 4*32≤yJ) ∨ (4*(k-r+w)= -32 ∧ 2*32≤yJ) ∨ 0≤4*(k-r+w):=by
    by_cases hz72:z=0
    ·have hh:=jzero rfl hz72
     clear * - hh hb0
     omega
    have:=h.cz
    omega
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases (Narrow73.zero0 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 2 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 3 ζ z0x0 erz ezr h.q.hc h.pay.pole.1 un z0x1 z0x2 z0x3 d0x4
  ·rcases (Narrow73.zero1 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 4 ζ erz h.q.hc ezr h.pay.pole.1 un h.q.hL h.q.hX z0x1 d0x1 z0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 5 ζ erz h.q.hc ezr h.pay.pole.1 un h.q.hL h.q.hX z0x1 d0x2 z0x0
  ·rcases (Narrow73.zero2 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 6 ζ ezr h.q.hc erz h.pay.pole.1 un h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero3 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 7 ζ ezr h.q.hc erz h.pay.pole.1 un h.q.hL h.q.hX z0x1 d0x1 z0x0
  ·rcases (Narrow73.zero4 jetCost z0x0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases cashZ with d1x0|d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 0 d2x0 h.q.hv.1 kwz ez z0x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 8 ζ h.so kz d2x0 ez h.q.hc h.b0 h.q.hi h.pay.pole.1 ut h.q.hL d0x1 z0x1 d0x2 z0x0
    ·exact False.elim (FQ.f3 lp7463d95dbdk6 1 d0x0 d1x0)
    ·exact False.elim (FQ.f3 lp7463d95dbdk6 2 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 9 ζ h.so h.q.he.2 kwz ez h.q.hc h.b0 h.q.hi h.pay.pole.1 ut h.q.hL d0x1 z0x1 z0x0 d1x1
    ·exact False.elim (FQ.f3 lp7463d95dbdk6 3 d1x0 z0x0)
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp7463d95dbdk8 1 h.q.hv.1 kwz ez d1x0 z0x0)
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 10 ζ h.q.he.2 d1x0 d2x0 h.q.hc h.b0 d3x0 h.so uk h.q.hL h.q.hX z0x1 d0x2 d0x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (8) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 11 ζ d5x0 d1x0 d2x0 h.q.hc h.q.hK h.pay.pole.1 ut h.q.hL h.q.hX z0x1 d0x2 z0x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 13 ζ h.q.he.2 d5x0 d3x1 h.q.hc d2x0 h.q.hi h.pay.pole.1 ut ay h.q.hL h.q.hX z0x1 d4x0 d0x2 d0x0
       ·rcases step53 k (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 12 ζ d1x0 d6x0 h.q.hc d2x0 h.pay.pole.1 ut h.q.hL h.q.hX z0x1 kz d0x2 z0x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 13 ζ h.so d7x0 d6x0 h.q.hc h.b0 h.pay.pole.1 ut d2x0 h.q.hL h.q.hX z0x1 d0x2 d0x0
          ·exact False.elim (FQ.f7 lp7463d95dbdk9 3 h.so h.q.hv.1 d6x0 h.b0 d5x0 ez d7x0 d0x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 14 ζ d1x0 h.q.hc d5x0 d2x0 h.pay.pole.1 ut h.q.hi h.q.hL h.q.hX z0x1 ez d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 5 ζ h.q.he.2 d3x1 h.q.hc h.b0 d3x2 h.so h.pay.pole.1 ut h.q.hL h.q.hX z0x1 d2x0 d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 6 ζ d3x1 h.q.he.2 h.so h.q.hc h.b0 d3x2 h.pay.pole.1 ut h.q.hL h.q.hX z0x1 d2x0 d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 5 ζ h.q.he.2 d3x1 h.q.hc h.b0 d3x2 h.so h.pay.pole.1 ut h.q.hL h.q.hX z0x1 d2x0 d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 7 ζ h.so ez d3x1 h.q.hc h.b0 d3x2 h.pay.pole.1 ut h.q.he.2 h.q.hL h.q.hX z0x1 h.q.hi d0x2 z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 7 ζ h.so ez d3x1 h.q.hc h.b0 d3x2 h.pay.pole.1 ut h.q.he.2 h.q.hL h.q.hX z0x1 h.q.hi d0x2 z0x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk14 15 ζ kz ve h.q.hc d2x0 h.q.hv.2 h.pay.pole.1 ut d3x0 h.q.hL h.q.hX z0x1 d0x2 z0x0
      ·rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exact False.elim (FQ.f5 lp7463d95dbdk7 5 d3x1 d4x0 ve d2x0 z0x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk15 0 ζ ut d4x0 h.q.hi h.q.hc d3x0 d2x0 h.pay.pole.1 h.q.hL h.q.hX z0x1 d0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp7463d95dbdk15 1 ζ ez kwz h.q.he.2 h.q.hc h.q.hi kz h.pay.pole.1 ut h.q.hL h.q.hX z0x1 d0x1 d0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,dSpec] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 8 ζ h.q.hi d0x0 h.q.he.2 h.q.hK h.so h.q.hc h.b0 h.q.hv.2 h.pay.pole.1 ut h.q.hL h.q.hX z0x1 jetCost hg
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 14 ζ z0x0 d0x0 h.q.he.2 h.so h.q.hc h.b0 h.q.hv.2 av h.pay.pole.1 un h.q.hL h.q.hX z0x1 jetCost hg
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 9 ζ h.so z0x0 h.q.hv.2 h.q.hi her gr h.b0 ie h.pay.pole.1 ut h.q.hL d0x0 z0x1 jetCost cm
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 10 ζ h.so z0x0 h.q.hv.2 h.q.hi gr h.q.he.2 h.b0 cm h.pay.pole.1 ut h.q.hL h.q.hX z0x1 jetCost d0x0
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 6 d0x0 z0x0)
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 11 ζ h.so d1x0 h.q.he.2 h.q.hi h.q.hc h.b0 hg h.q.hv.2 h.pay.pole.1 ut d0x1 h.q.hX z0x2 jetCost z0x0
    ·rcases step53 r (33) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk27 15 ζ d1x0 ie h.q.ha ef hg h.b0 d3x0 h.so h.q.hc ut h.pay.pole.1 d0x1 h.q.hX z0x2 jetCost her
      ·exact False.elim (FQ.f5 lp7463d95dbdk7 0 d3x3 d1x0 d3x1 d0x0 hg d2x0)
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 12 ζ cm h.so d4x0 d3x0 h.b0 d2x0 h.pay.pole.1 ut d0x1 h.q.hX z0x2 ef jetCost z0x0
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp7463d95dbdk1 1 d5x0 h.q.he.2 d2x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 13 ζ h.q.he.2 cm ie h.q.hi h.so d3x0 h.b0 d5x0 h.pay.pole.1 ut d0x1 h.q.hX z0x2 jetCost z0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 0 ζ d3x0 h.so av d3x1 h.q.hv.2 h.b0 h.q.he.2 d1x0 h.pay.pole.1 un d0x1 h.q.hX z0x2 jetCost d0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 1 ζ d1x0 d3x1 h.q.hv.2 d0x0 h.so h.b0 av h.q.he.2 h.pay.pole.1 un d0x1 h.q.hX z0x2 jetCost d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 2 ζ av d0x0 h.q.he.2 d3x1 d1x0 h.b0 h.so h.q.hv.2 h.pay.pole.1 un d0x1 h.q.hX z0x2 jetCost d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 14 ζ hw ef ie h.q.he.2 gr h.b0 cm h.q.hi h.pay.pole.1 ut h.q.hL h.q.hX z0x2 jetCost d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk18 15 ζ hw ef ie h.q.he.2 gr h.b0 ut cm h.pay.pole.1 h.q.hi h.q.hL h.q.hX z0x2 jetCost z0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 0 ζ hw ef ie h.q.he.2 gr h.b0 h.pay.pole.1 cm h.q.hi ut h.q.hL h.q.hX z0x1 jetCost z0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,dSpec] at eqn3
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x0 hX wax1 hg lmu3 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 3 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x0 hX wax1 hg lmu3 d0x1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 10 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d0x0 wax1 hg xmu3 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 4 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x3 d0x0 wax1 hg xmu3 d0x1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 11 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d1x0 wax1 hg lmu3 xmu3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 12 ζ h.so hk h.q.hv.2 d0x2 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d0x3 d2x0 wax1 wax0 hg d0x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 5 ζ h.so hk h.q.hv.2 h.q.hi d0x2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x3 wax1 wax0 hg d2x0 d0x1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 13 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x2 wax1 hg lmu3 xmu3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 14 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d0x1 d0x2 wax1 wax0 hg d0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 6 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x1 d0x2 wax1 wax0 hg d2x0 d0x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk37 15 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 wax2 d0x1 hg d0x0 wax1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 7 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 wax2 d0x1 hg d0x0 wax1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 0 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d0x0 d0x3 hg xmu3 wax1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 8 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 d0x0 d0x3 hg xmu3 wax1
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 1 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d1x0 d0x3 hg lmu3 xmu3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 9 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax3 d1x0 d0x3 hg lmu3 xmu3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 2 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax3 d0x2 hg lmu3 xmu3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 3 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d0x1 wax3 d0x2 wax0 hg d0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 10 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x1 wax3 d0x2 wax0 hg d2x0 d0x0
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 4 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x1 d1x0 wax1 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 11 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x1 d1x0 wax1 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 5 ζ hk h.q.hv.2 h.so wax2 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d1x0 wax1 hg d0x0 wax3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 12 ζ h.so hk h.q.hv.2 h.q.hi wax2 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x3 d1x0 wax1 hg d0x0 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 6 ζ hk h.q.hv.2 h.so d0x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x3 d1x0 xmu3 hg lmu3 wax3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 13 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x3 d1x0 xmu3 hg lmu3 wax3
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 7 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x2 xmu3 hg lmu3 wax3
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 8 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un d0x1 d0x2 d0x0 wax0 hg wax3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 14 ζ h.so hk h.q.hv.2 h.q.hi h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut d0x1 d0x2 d0x0 wax0 hg d2x0 wax3
   ·rcases eqn3 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 9 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax1 d0x1 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk28 15 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax1 d0x1 wax0 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 10 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 0 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax1 d0x3 wax0 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 11 ζ hk h.q.hv.2 h.so d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un wax1 d0x3 wax0 hg d0x0 wax2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 1 ζ h.so hk h.q.hv.2 h.q.hi d1x0 h.q.hc h.b0 h.q.he.2 h.pay.pole.1 ut wax1 d0x3 wax0 hg d0x0 wax2
    ·rcases nu3 with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 7 ζ hk h.q.hv.2 h.so rv d1x0 h.q.hc h.b0 h.q.he.2 av h.pay.pole.1 un d0x2 xmu3 hg lmu3 wax2
     ·rcases nu with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 12 ζ h.so hk h.q.hv.2 d2x0 h.q.hc h.b0 av h.q.he.2 h.pay.pole.1 un rv d0x2 xmu lmu hg wax2
      ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 2 ζ h.so hk h.q.hv.2 h.q.hi d1x0 g0x0 h.b0 h.q.he.2 h.pay.pole.1 ut wax1 d0x2 wax0 d3x0 cm wax2
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 1 ζ re d4x0 hk g0x0 h.b0 h.so rv h.pay.pole.1 ut wax1 d0x2 wax0 cm wax2
        ·have vr:=hv d4x0
         rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 3 ζ h.so h.q.hv.2 hk g0x0 h.b0 h.q.hi h.q.he.2 h.pay.pole.1 ut wax1 d0x2 wax0 d5x0 cm d2x0 wax2
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 2 ζ d6x0 ie h.q.hi g0x0 h.b0 h.so h.pay.pole.1 ut wax1 d0x2 wax0 hk cm h.q.he.2 wax2
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,dSpec] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 6 ζ hk h.q.hv.2 h.so d0x0 av h.b0 h.q.he.2 cm h.pay.pole.1 un y hX xmu3 lmu3 y3 d1x0 g0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 7 ζ cm hk h.q.hv.2 d1x0 d0x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un y rv xmu3 av y3 lmu3 g0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7463d95dbdk39 8 ζ cm hk h.q.hv.2 d0x0 d1x0 h.so h.b0 h.q.hi h.q.he.2 h.pay.pole.1 un xmu3 lmu y av y3 xmu g0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7463d95dbdk38 13 ζ h.so hk h.q.hv.2 h.q.hi d0x0 h.q.he.2 h.b0 cm h.pay.pole.1 ut y rv xmu3 lmu3 y3 d1x0 g0x0
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,dSpec] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·rcases (Narrow73.main2 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (31) with d2x0|d2x0
      ·exact False.elim (FQ.f8 lp7463d95dbdk10 2 h.so high.eq h.q.hv.1 h.q.ha h.b0 hg d2x0 h.q.hv.2 wax0)
      ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 3 d3x0 h.q.he.2 d2x0)
       ·exact False.elim (FQ.f7 lp7463d95dbdk9 0 h.q.hv.1 h.so ie h.b0 d3x0 hw h.q.hv.2 wax0)
     ·exact False.elim (FQ.f5 lp7463d95dbdk7 1 d1x3 high.eq d1x1 hg hw wax0)
   ·rcases (Narrow73.main3 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (14) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (13) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 0 d3x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
       ·rcases step53 r (28) with d4x0|d4x0
        ·exact False.elim (FQ.f9 lp7463d95dbdk11 1 h.q.hv.1 high.eq d3x0 h.q.ha ie h.so hg d4x0 h.b0 wax0)
        ·rcases step53 k (17) with d5x0|d5x0
         ·rcases step53 i (0) with d6x0|d6x0
          ·exact False.elim (FQ.f6 lp7463d95dbdk8 2 d6x0 h.q.hv.1 h.so d5x0 d4x0 h.b0 wax0)
          ·rcases h.highCash64 high with ⟨d7x0,d7x1⟩|d7x0|⟨d7x0,d7x1,d7x2,d7x3⟩|⟨d7x0,d7x1,d7x2,d7x3⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 4 ζ h.q.hv.2 h.so d6x0 av d3x0 g0x0 d7x0 cm ie h.b0 h.q.hL h.q.hX wax1 high.eq wax0 d0x1
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 5 ζ h.q.hv.2 d6x0 h.pay.pole.1 cm d4x0 g0x0 d3x0 high.eq ut h.q.hL h.q.hX wax1 d7x0 wax0 d0x1
           ·exact False.elim (FQ.f9 lp7463d95dbdk11 2 h.q.hv.1 high.eq h.q.he.2 d7x1 h.q.hv.2 h.b0 h.so hg d1x0 wax0)
           ·exact False.elim (FQ.f9 lp7463d95dbdk11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 d7x2 hg d1x0 wax0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 6 ζ h.q.hi d4x0 h.pay.pole.1 d1x0 la h.b0 d2x0 d5x0 wax0 high.eq ut h.q.hL h.q.hX wax1 h.q.hc d0x1
      ·exact False.elim (FQ.f6 lp7463d95dbdk8 4 high.eq d2x1 d2x3 d1x0 hg h.q.he.2 wax0)
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 3 ζ d1x0 h.q.he.1 wax0 g0x0 h.b0 d2x0 h.pay.pole.1 ut h.q.hL h.q.hX wax1 h.so cm d0x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 7 ζ d2x0 ie high.eq h.q.hi d1x0 g0x0 wax0 h.pay.pole.1 ut h.q.hL h.q.hX wax1 d2x1 cm d0x1
   ·rcases (Narrow73.main4 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2,d0x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 8 ζ av high.eq h.b0 h.so h.q.hv.2 h.q.hc h.q.he.2 d0x3 h.pay.pole.1 un wax1 wax2 wax3 hg wax0
   ·rcases (Narrow73.main5 extraJ wax0 (by decide)) with ⟨d0x0,d0x1,d0x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 5 h.q.hv.2 h.q.hv.1 d3x0 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
       ·rcases step53 k (20) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 4 ζ ie h.q.hv.1 d4x0 h.b0 g0x0 h.so cm d3x0 h.pay.pole.1 ut h.q.hL wax1 wax2 d0x2 wax0
        ·rcases step53 r (22) with d5x0|d5x0
         ·exact False.elim (FQ.f5 lp7463d95dbdk7 2 hg high.eq d4x0 h.q.ha d5x0 wax0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 5 ζ h.so d5x0 g0x0 h.b0 d2x0 cm d3x0 h.pay.pole.1 ut h.q.hL wax1 wax2 d0x2 wax0
      ·exact False.elim (FQ.f6 lp7463d95dbdk8 6 d1x0 d2x1 high.eq d2x3 h.q.he.2 hg wax0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 6 ζ d1x0 h.so h.q.hi h.q.hv.2 g0x0 h.b0 ie cm h.pay.pole.1 ut h.q.hL wax1 wax2 d0x2 wax0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases extraJ with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2,_⟩|⟨d0x0,d0x1⟩
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 5 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 6 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk3 12 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 8 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk4 13 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 1 d0x0 wax0)
     ·exact False.elim (FQ.f3 lp7463d95dbdk5 4 d0x0 wax0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 7 ζ h.q.hi h.q.he.2 ie g0x0 cm high.w2 h.pay.pole.1 ut h.q.hL h.q.hX y7 high.w5 d0x1 wax0
    ·rcases (Narrow73.main7 extraJ wax0 (by decide)) with ⟨d0x0,d0x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 8 ζ ge8 h.q.he.2 h.q.hi ie g0x0 cm high.w2 h.pay.pole.1 ut h.q.hL h.q.hX wax1 high.w5 d0x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 9 ζ av high.eq h.q.hv.2 g0x1 d0x0 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hL h.q.hX y y3 g0x0
   ·rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exact False.elim (FQ.f9 lp7463d95dbdk11 7 h.q.hv.2 h.q.hv.1 h.so d3x0 high.eq h.q.ha h.b0 g0x0 h.q.he.2 d0x0)
      ·rcases step53 r (44) with d4x0|d4x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 8 ie high.eq h.b0 h.q.ha h.q.hv.1 h.so g0x0 d3x0 d4x0 d0x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 9 ζ d4x0 h.so h.q.he.2 h.pay.pole.1 h.b0 d2x0 g0x0 g0x1 ut d0x1 h.q.hX y y3 d0x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 14 d1x0 high.eq d2x1 h.q.he.2 g0x0 d2x3 d0x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 10 ζ d1x0 ie g0x1 h.b0 g0x0 h.pay.pole.1 h.q.hi h.q.hv.2 ut d0x1 h.q.hX y h.so y3 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 10 ζ g0x1 h.q.he.1 g0x0 h.q.ha lm d1x0 ie d2x0 high.eq h.q.hL h.q.hX y av y3 d0x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·rcases step53 r (42) with d4x0|d4x0
       ·exact False.elim (FQ.f7 lp7463d95dbdk9 4 d2x1 h.q.hv.2 h.q.ha high.eq d4x0 g0x0 lm h.q.hv.1)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 11 ζ high.eq d3x0 g0x1 d4x0 d1x0 g0x0 d2x2 h.pay.pole.1 ut h.q.hL h.q.hX y y3 d0x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 12 ζ high.eq d2x1 g0x1 d3x0 d1x0 g0x0 h.q.he.1 h.q.hi h.pay.pole.1 ut h.q.hL h.q.hX y y3 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 13 ζ g0x1 g0x0 h.q.hi d1x0 lm h.q.ha high.eq d2x1 h.pay.pole.1 ut h.q.hL h.q.hX y y3 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 14 ζ d1x0 g0x0 h.q.he.1 ie lm g0x1 high.eq h.pay.pole.1 ut h.q.hL h.q.hX y d2x1 y3 d0x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk29 15 ζ g0x1 high.eq g0x0 lm h.q.hi ie d2x1 d1x0 h.pay.pole.1 ut h.q.hL h.q.hX y y3 d0x0
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact False.elim (FQ.f1 lp7463d95dbdk0 1 d2x0 d1x4)
     ·rcases splitGap53 h.q.hp (by decide) (21) with d3x0|d3x0
      ·exact False.elim (FQ.f7 lp7463d95dbdk9 1 d1x0 h.q.he.2 high.w2 h.q.hv.2 d3x0 high.eq d1x1 g0x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 0 ζ high.eq h.q.hv.2 g0x1 g0x0 d3x0 h.q.hi ie h.pay.pole.1 ut h.q.hL h.q.hX y d1x1 y3 d0x0
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 8 d2x2 high.w2 d1x0 h.q.he.2 h.q.hi d1x1)
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 9 d1x0 d2x1 ie high.w2 d1x1)
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 10 ie d2x1 d1x0 high.w2 d1x1)
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·rcases step53 r (66) with d1x0|d1x0
    ·exact False.elim (FQ.f8 lp7463d95dbdk10 5 h.q.hv.1 h.q.hv.2 d0x0 h.q.ha d1x0 high.eq h.b0 h.so g0x0)
    ·rcases step53 r (68) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (61) with d4x0|d4x0
       ·rcases splitMultiple53 hb0 (by decide) (14) with d5x0|d5x0
        ·exact False.elim (FQ.f8 lp7463d95dbdk10 6 h.q.ha g0x0 d5x0 h.so high.eq h.q.hv.1 h.q.hv.2 d2x0 h.b0)
        ·exact False.elim (FQ.f6 lp7463d95dbdk8 15 h.q.hv.2 h.q.hv.1 h.b0 d4x0 d1x0 h.so d5x0)
       ·rcases splitGap53 h.q.hp (by decide) (33) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact False.elim (FQ.f9 lp7463d95dbdk11 9 high.eq h.q.hv.1 h.b0 d6x0 la h.q.he.2 d0x0 d5x0 h.q.ha g0x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 1 ζ high.eq g0x1 d3x0 d5x0 d6x0 d4x0 h.q.ha d0x0 h.pay.pole.1 ut h.q.hL h.q.hX y h.q.he.2 y3
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 11 ζ g0x0 ut d3x0 h.b0 d0x0 h.q.he.1 h.pay.pole.1 cm h.q.hL h.q.hX y h.so y3 d5x0
      ·exact False.elim (FQ.f5 lp7463d95dbdk7 6 g0x0 d3x1 high.eq d2x0 d3x3 d0x0)
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 12 ζ h.b0 g0x0 h.q.he.2 d0x0 d3x0 cm h.pay.pole.1 ut h.q.hL h.q.hX y h.so y3 d2x0
      ·rcases splitMultiple53 hb0 (by decide) (14) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 2 ζ g0x1 av d3x1 h.q.hv.2 g0x0 high.eq h.b0 h.so d3x0 h.pay.pole.1 h.q.he.2 h.q.hL h.q.hX y y3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 3 ζ h.q.he.2 g0x0 h.q.hi d2x0 high.eq d3x0 cm h.pay.pole.1 ut h.q.hL h.q.hX y d3x1 y3 d4x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 4 ζ g0x0 lm d1x0 h.q.ha high.eq ie h.b0 d0x0 cm h.pay.pole.1 ut d0x1 d0x2 y y3 h.so
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 5 ζ d1x0 g0x0 h.q.hi high.eq high.w2 h.q.he.2 cm h.pay.pole.1 ut d0x1 d0x2 y d1x1 y3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7463d95dbdk19 13 ζ d0x0 g0x0 h.q.hi h.q.he.2 ie cm high.w2 h.pay.pole.1 ut h.q.hL h.q.hX y high.w5 y3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,dSpec] at y3
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp7463d95dbdk30 6 ζ av high.eq h.q.hv.2 high.w2 g0x1 h.b0 h.q.he.2 h.so h.pay.pole.1 un h.q.hL h.q.hX y y3 cm
private theorem geFartrialCases73jskipz {k r w a G i xT H:ℤ}
  (m:(G=H → 4*(k-r+w)=H → 0≤xT) ∧ (k-r+w<0 → a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w)):
  0≤4*(k-r+w) ∨ a+2*G≤k+2*w ∨ 2*G+r-i≤2*k+2*w:=by
 by_cases n:k-r+w<0
 ·exact .inr (m.2 n)
 left
 omega
theorem trialCases73jskipz:JRules72 .z .skip 32 ⟨103841877612888,103841877612888,-400429363393032,94641501663204,105573180033312,-200214681696516,-9200375949684,0,38643844461618,160162067312056,0,410039668114464768,-109624970709021,0,15037100272925,0,2155818785719⟩ 0 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW yJ h lev hb0 hz cost mix jetCost jzero
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,JSpec72,zSpec72] at jetCost
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[z0x0,erz,ezr,h.q.hc,h.pay.pole.1,un,z0x1,z0x3]
  ·linarith only[erz,h.q.hc,ezr,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·linarith only[ezr,h.q.hc,erz,h.pay.pole.1,un,h.q.hL,z0x1,z0x0]
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lp7463d95dbdk8 0 d0x0 h.q.hv.1 kwz ez z0x0)
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[d1x0,kz,d0x0,ez,h.q.hc,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x1,z0x0]
    ·linarith only[ut,d1x1,d1x0,h.q.hc,h.q.hi,h.pay.pole.1,ez,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 hg ie hw hf hp cost mix jetCost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[JSpec72,zSpec72] at jetCost
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases geFartrialCases73jskipz more with d0x0|d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.so,d0x0,h.q.he.2,h.q.hi,h.q.hv.2,h.q.hc,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
    ·linarith only[h.so,z0x0,h.q.he.2,h.q.hv.2,h.q.hc,h.b0,av,d1x0,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[z0x0,d0x0,h.q.he.2,h.so,h.q.hc,h.b0,h.q.hv.2,av,h.pay.pole.1,un,h.q.hL,z0x1,hg]
   ·linarith only[h.so,d0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,z0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.so,z0x0,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,d0x0,h.pay.pole.1,ut,h.q.hL,z0x1,hg]
   ·rcases step53 r (36) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (34) with d3x0|d3x0
      ·exact False.elim (FQ.f8 lp7463d95dbdk10 4 h.so z0x0 h.q.ha h.q.hv.2 h.b0 d3x0 d0x0 h.q.hv.1 hg)
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases step53 i (0) with d5x0|d5x0
        ·rcases step53 k (14) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 12 z0x0 d5x0 d3x0 h.so h.b0 h.q.hv.1 d6x0)
         ·linarith only[cm,z0x0,h.q.he.2,h.q.hi,d2x0,h.q.hc,av,d0x0,h.pay.pole.1,h.q.ha,h.q.hL,z0x1,d6x0]
        ·rcases step53 k (13) with d6x0|d6x0
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 13 h.q.hv.2 z0x0 d6x0 h.so h.b0 h.q.hv.1 d3x0)
         ·linarith only[cm,h.q.he.2,z0x0,d5x0,ut,d4x0,d6x0,h.pay.pole.1,d2x0,h.q.hL,z0x1,d3x0]
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 4 gr d1x0 d4x0)
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 5 gr d1x0 d4x0)
       ·exact False.elim (FQ.f2 lp7463d95dbdk1 6 gr d1x0 d4x0)
     ·exact False.elim (FQ.f5 lp7463d95dbdk7 4 d2x3 z0x0 d1x0 d2x1 d0x0 hg)
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·linarith only[cm,z0x0,d3x0,h.so,d2x0,h.b0,h.q.he.2,h.pay.pole.1,ut,h.q.hL,z0x1,d1x0]
      ·rcases step53 k (16) with d4x0|d4x0
       ·exact False.elim (FQ.f3 lp7463d95dbdk6 4 z0x0 d4x0 d3x3 d1x0)
       ·linarith only[cm,z0x0,h.q.hi,h.q.he.2,ie,d1x0,d2x0,d4x0,h.pay.pole.1,ut,h.q.hL,z0x1]
     ·linarith only[av,z0x0,d2x1,d0x0,h.q.he.2,h.b0,h.so,h.q.hv.2,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[d2x1,h.q.hv.2,h.so,d0x0,z0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
     ·linarith only[z0x0,h.q.hv.2,h.so,d2x1,d0x0,h.b0,h.q.he.2,av,h.pay.pole.1,un,h.q.hL,z0x1,d2x0]
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact False.elim (FQ.f3 lp7463d95dbdk3 6 d0x0 z0x0)
   ·linarith only[h.so,ie,h.q.he.2,her,gr,h.b0,cm,h.q.hi,h.pay.pole.1,ut,d0x1,z0x2,z0x0]
   ·linarith only[hw,ie,h.q.he.2,her,gr,cm,h.q.hi,h.pay.pole.1,ut,h.q.hL,z0x2,d0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,ut,cm,h.pay.pole.1,h.q.hi,h.q.hL,z0x2,z0x0]
  ·linarith only[hw,ie,h.q.he.2,her,gr,h.pay.pole.1,cm,h.q.hi,ut,h.q.hL,z0x1,z0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hg ie hk hs hv hL hX cost mix jetCost jlog
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨N,nu3,lmu3,xmu3,nuq3,rest3,eqn3⟩:=jetCost
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn3 g0x0
   simp only[JSpec72,zSpec72] at eqn3
   have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax0,wax1,lmu3,d1x0,hg]
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,lmu,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,h.q.hi,hg]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d0x0,d1x0,h.q.hc,h.b0,lmu3,h.q.he.2,h.pay.pole.1,un,av,wax1,wax0,h.q.hi,hg]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax0,wax1,lmu3,d1x0,hg]
   ·rcases nu3 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·linarith only[hk,h.q.hv.2,h.so,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,wax3,wax0,hg,d1x0,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,h.q.hi,wax1]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,wax3,wax0,hg,wax1]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,h.q.hc,h.b0,h.q.he.2,h.pay.pole.1,ut,wax3,wax0,hg,d1x0,wax1]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,d0x0,lmu3,wax3]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,wax0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,hg,d1x0,lmu,wax3]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.so,hk,h.q.he.2,lmu3,wax0,h.q.hc,h.b0,d2x0,h.pay.pole.1,ut,hg,d0x0,h.q.hv.2,d1x0,wax3]
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,g0x0,h.b0,ie,h.pay.pole.1,ut,cm,wax1,d2x0,wax3]
   ·rcases nu3 with d0x0|d0x0
    ·linarith only[hk,h.q.hv.2,h.so,rv,d0x0,h.q.hc,h.b0,h.q.he.2,av,h.pay.pole.1,un,hg,lmu3,wax2]
    ·rcases nu with d1x0|d1x0
     ·linarith only[h.so,hk,h.q.hv.2,d1x0,h.q.hc,h.b0,av,h.q.he.2,h.pay.pole.1,un,rv,hg,lmu,wax2]
     ·rcases nearDiv53 nuq3 with d2x0|⟨d2x0,d2x1⟩
      ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,g0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d2x0,wax2]
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases jlz with d4x0|⟨d4x0,d4x1⟩|d4x0
        ·exact False.elim (FQ.f1 lp7463d95dbdk0 2 d4x0 wax0)
        ·exact False.elim (FQ.f1 lp7463d95dbdk0 3 wax0 d4x1)
        ·linarith only[re,d3x0,hk,g0x0,h.q.hK,rv,h.pay.pole.1,ut,cm,d4x0,wax2]
       ·have vr:=hv d3x0
        rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
        ·linarith only[h.so,h.q.hv.2,hk,g0x0,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,ut,cm,wax0,d4x0,d1x0,wax2]
        ·rcases jlz with d5x0|⟨d5x0,d5x1⟩|d5x0
         ·exact False.elim (FQ.f1 lp7463d95dbdk0 2 d5x0 wax0)
         ·exact False.elim (FQ.f1 lp7463d95dbdk0 4 d5x1 wax0)
         ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
          ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d6x0)
          ·linarith only[d6x0,ie,h.q.hi,g0x0,h.b0,h.so,h.pay.pole.1,ut,cm,d5x0,hk,h.q.he.2,wax2]
  ·have y3:=rest3 (by omega)
   simp only[JSpec72,zSpec72] at y3
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu3 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·linarith only[hk,h.q.hv.2,h.so,d0x0,av,h.b0,h.q.he.2,cm,h.pay.pole.1,un,y,hL,lmu3,d1x0,g0x0]
    ·linarith only[cm,hk,h.q.hv.2,d1x0,d0x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,y,rv,av,lmu3,g0x0]
   ·rcases nu with d1x0|d1x0
    ·linarith only[cm,hk,h.q.hv.2,d0x0,d1x0,h.so,h.b0,h.q.hi,h.q.he.2,h.pay.pole.1,un,lmu,y,av,lmu3,g0x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7463d95dbdk0 0 d2x0 g0x0)
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d0x0,h.q.he.2,h.b0,d2x1,h.pay.pole.1,ut,y,rv,lmu3,d1x0,g0x0]
     ·rcases nearDiv53 nuq3 with d3x0|⟨d3x0,d3x1⟩
      ·linarith only[h.so,d2x1,h.q.hv.2,h.q.hi,d0x0,hk,h.b0,h.q.he.2,h.pay.pole.1,ut,y,d3x0,lmu3,d1x0,d2x0]
      ·rcases nearDiv53 nuq with d4x0|⟨d4x0,d4x1⟩
       ·linarith only[h.so,d3x0,h.q.hv.2,h.q.hi,d2x1,h.b0,h.q.he.2,h.pay.pole.1,ut,hk,d4x0,y,d1x0,d2x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[d3x0,re,d5x0,d4x1,h.q.hK,rv,h.pay.pole.1,ut,d2x1,y,hk,d2x0]
        ·have vr:=hv d5x0
         rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp7463d95dbdk1 2 vr h.q.he.2 d6x0)
         ·linarith only[d3x0,d6x0,ie,h.q.hi,d4x1,h.b0,h.so,h.pay.pole.1,ut,hk,d2x1,y,h.q.he.2,d2x0]
     ·linarith only[h.so,hk,h.q.hv.2,h.q.hi,d2x1,d0x0,h.b0,h.q.he.2,h.pay.pole.1,ut,y,rv,lmu3,d1x0,cm]
 ·intro k r e w a H G c b v i p T u z L xT yT yW yJ h lev hb0 high cost restY mainY restJ mainJ jlog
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
  ·have jlz : L<0 ∨ (2*32≤L ∧ L<4*32) ∨ 6*32≤L:=by
     have hh:=jlog rfl g0x0
     clear * - hh
     omega
   have extraJ:=mainJ g0x0
   simp only[Main,JSpec72,zSpec72] at extraJ
   have extra:=mainY g0x0
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 0 hw high.eq h.b0 h.q.hv.2 h.q.hv.1 h.so h.q.ha wax0 hg)
   ·exact False.elim (FQ.f8 lp7463d95dbdk10 1 h.q.hv.1 hw h.q.hv.2 h.q.ha h.so h.b0 wax0 high.eq hg)
   ·linarith only[high.eq,h.so,av,h.q.hv.2,un,h.q.hc,h.b0,h.pay.pole.1,hg,la,wax1,wax2,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (13) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp7463d95dbdk11 0 d2x0 high.eq h.q.hv.2 h.q.hv.1 h.q.ha h.so h.b0 h.q.he.2 hg wax0)
      ·rcases step53 r (28) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp7463d95dbdk11 1 h.q.hv.1 high.eq d2x0 h.q.ha ie h.so hg d3x0 h.b0 wax0)
       ·rcases step53 k (17) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact False.elim (FQ.f6 lp7463d95dbdk8 2 d5x0 h.q.hv.1 h.so d4x0 d3x0 h.b0 wax0)
         ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
          ·linarith only[h.q.hv.2,h.so,d5x0,av,d2x0,g0x0,d6x0,cm,ie,h.b0,h.q.hL,wax1,high.eq,wax0]
          ·linarith only[h.q.hv.2,d5x0,h.pay.pole.1,cm,d3x0,g0x0,d2x0,high.eq,ut,h.q.hL,wax1,d6x0,wax0]
          ·exact False.elim (FQ.f9 lp7463d95dbdk11 2 h.q.hv.1 high.eq h.q.he.2 d6x1 h.q.hv.2 h.b0 h.so hg d0x0 wax0)
          ·exact False.elim (FQ.f9 lp7463d95dbdk11 3 h.q.hv.1 high.eq h.so h.q.he.2 h.b0 d6x2 hg d0x0 wax0)
        ·linarith only[cm,d2x0,h.pay.pole.1,la,g0x0,h.b0,d1x0,d4x0,wax0,high.eq,ut,h.q.hL,wax1,d3x0]
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 4 high.eq d1x1 d1x3 d0x0 hg h.q.he.2 wax0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·linarith only[d0x0,h.q.he.1,wax0,g0x0,h.b0,d1x0,h.pay.pole.1,ut,h.q.hL,wax1,h.so,cm]
     ·linarith only[d1x0,ie,high.eq,h.q.hi,d0x0,g0x0,wax0,h.pay.pole.1,ut,h.q.hL,wax1,d1x1,cm]
   ·linarith only[av,high.eq,h.b0,h.so,h.q.hv.2,h.q.hc,h.q.he.2,hg,h.pay.pole.1,un,wax1,wax3,wax0]
   ·rcases splitGap53 h.q.hp (by decide) (11) with d0x0|d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp7463d95dbdk11 5 h.q.hv.2 h.q.hv.1 d2x0 h.q.ha high.eq h.q.he.2 h.b0 hg h.so wax0)
      ·rcases step53 k (20) with d3x0|d3x0
       ·linarith only[ie,h.q.hv.1,d3x0,h.b0,g0x0,h.so,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
       ·rcases step53 r (22) with d4x0|d4x0
        ·exact False.elim (FQ.f5 lp7463d95dbdk7 2 hg high.eq d3x0 h.q.ha d4x0 wax0)
        ·linarith only[wax0,h.so,d4x0,g0x0,h.b0,d1x0,cm,d2x0,h.pay.pole.1,ut,h.q.hL,wax2]
     ·exact False.elim (FQ.f6 lp7463d95dbdk8 6 d0x0 d1x1 high.eq d1x3 h.q.he.2 hg wax0)
    ·linarith only[d0x0,h.so,h.q.hi,h.q.hv.2,g0x0,h.b0,ie,cm,h.pay.pole.1,ut,h.q.hL,wax2,wax0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hi,h.q.hv.2,h.q.he.2,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,y7,high.w5,wax0]
    ·linarith only[ge8,h.q.he.2,h.q.hv.2,h.q.hi,g0x0,cm,high.w2,h.pay.pole.1,ut,h.q.hL,wax1,high.w5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,g0x1,high.w2,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,g0x1,h.q.hv.2,high.w2,high.eq,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y3:=restJ (by omega)
   simp only[JSpec72,zSpec72] at y3
   linarith only[av,high.eq,h.q.hv.2,high.w2,g0x1,h.b0,h.q.he.2,h.so,h.pay.pole.1,un,h.q.hL,y,g0x0]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
