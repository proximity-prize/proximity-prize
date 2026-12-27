import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay72PriceProofE3263x48tr7
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lpb4e2a6ebcar0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lpb4e2a6ebcar1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lpb4e2a6ebcar2:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lpb4e2a6ebcar3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lpb4e2a6ebcar4:FQ.R:=.le (.v 1) (.k 27)
private noncomputable def lpb4e2a6ebcar5:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 1) (.v 0))
private noncomputable def lpb4e2a6ebcar6:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lpb4e2a6ebcar7:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lpb4e2a6ebcar8:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lpb4e2a6ebcar9:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lpb4e2a6ebcar10:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 1)) (.mul (2) (.v 2)))
private noncomputable def lpb4e2a6ebcar11:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def lpb4e2a6ebcar12:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 2)) (.v 1)) (.mul (2) (.v 0)))
private noncomputable def lpb4e2a6ebcar13:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lpb4e2a6ebcar14:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lpb4e2a6ebcar15:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lpb4e2a6ebcar16:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lpb4e2a6ebcar17:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lpb4e2a6ebcar18:FQ.R:=.eq (.v 1) (.sub (.add (.mul (2) (.v 2)) (.v 3)) (.v 4))
private noncomputable def lpb4e2a6ebcar19:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 0))
private noncomputable def lpb4e2a6ebcar20:FQ.R:=.eq (.v 2) (.k 32)
private noncomputable def lpb4e2a6ebcar21:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def lpb4e2a6ebcar22:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 0)) (.v 3)) (.k 0)
private noncomputable def lpb4e2a6ebcar23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lpb4e2a6ebcar24:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def lpb4e2a6ebcar25:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 4))
private noncomputable def lpb4e2a6ebcar26:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 5)
private noncomputable def lpb4e2a6ebcar27:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 12))
private noncomputable def lpb4e2a6ebcar28:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 4)) (.v 3))) (.mul (32) (.k 2))
private noncomputable def lpb4e2a6ebcar29:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lpb4e2a6ebcar30:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 2)) (.v 1)) (.v 3))
private noncomputable def lpb4e2a6ebcar31:FQ.R:=.le (.v 5) (.sub (.add (.mul (2) (.v 3)) (.v 4)) (.mul (4) (.v 6)))
private noncomputable def lpb4e2a6ebcar32:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lpb4e2a6ebcar33:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 6)) (.mul (2) (.v 4)))
private noncomputable def lpb4e2a6ebcar34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lpb4e2a6ebcar35:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 3)
private noncomputable def lpb4e2a6ebcar36:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 3))
private noncomputable def lpb4e2a6ebcar37:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 2)) (.v 5)) (.v 4))
private noncomputable def lpb4e2a6ebcar38:FQ.R:=.le (.sub (.v 4) (.v 3)) (.mul (2) (.k 10))
private noncomputable def lpb4e2a6ebcar39:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 6)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def lpb4e2a6ebcar40:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lpb4e2a6ebcar41:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpb4e2a6ebcar42:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def lpb4e2a6ebcar43:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lpb4e2a6ebcar44:FQ.R:=.le (.v 6) (.k 22)
private noncomputable def lpb4e2a6ebcar45:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 5)) (.v 3)))
private noncomputable def lpb4e2a6ebcar46:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 5) (.v 2))
private noncomputable def lpb4e2a6ebcar47:FQ.R:=.le (.v 6) (.k 23)
private noncomputable def lpb4e2a6ebcar48:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def lpb4e2a6ebcar49:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lpb4e2a6ebcar50:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpb4e2a6ebcar51:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 1)) (.k 1)) (.v 5)) (.v 3)) (.sub (.add (.mul (3) (.v 5)) (.v 6)) (.mul (2) (.v 0)))
private noncomputable def lpb4e2a6ebcar52:FQ.R:=.le (.mul (5) (.v 0)) (.add (.add (.sub (.add (.mul (4) (.v 1)) (.mul (4) (.v 2))) (.mul (2) (.v 3))) (.mul (5) (.v 4))) (.k 2))
private noncomputable def lpb4e2a6ebcar53:FQ.R:=.eq (.v 1) (.k 32)
private noncomputable def lpb4e2a6ebcar54:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lpb4e2a6ebcar55:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 6) (.v 2)) (.v 0)))
private noncomputable def lpb4e2a6ebcar56:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 3)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lpb4e2a6ebcar57:FQ.R:=.le (.v 6) (.k 27)
private noncomputable def lpb4e2a6ebcar58:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lpb4e2a6ebcar59:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def lpb4e2a6ebcar60:FQ.R:=.le (.add (.v 0) (.mul (3) (.v 1))) (.v 2)
private noncomputable def lpb4e2a6ebcar61:FQ.R:=.le (.k 32) (.v 3)
private noncomputable def lpb4e2a6ebcar62:FQ.R:=.le (.add (.v 4) (.v 0)) (.v 5)
private noncomputable def lpb4e2a6ebcar63:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 6)) (.mul (2) (.v 3)))) (.add (.mul (3) (.sub (.v 2) (.v 4))) (.v 5))
private noncomputable def lpb4e2a6ebcar64:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 6) (.v 5))
private noncomputable def lpb4e2a6ebcar65:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lpb4e2a6ebcar66:FQ.R:=.le (.sub (.v 7) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpb4e2a6ebcar67:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 2)) (.v 5))
private noncomputable def lpb4e2a6ebcar68:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def lpb4e2a6ebcar69:FQ.R:=.le (.sub (.v 6) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lpb4e2a6ebcar70:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 7)
private noncomputable def lpb4e2a6ebcar71:FQ.R:=.le (.v 5) (.k 27)
private noncomputable def lpb4e2a6ebcar72:FQ.R:=.le (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def lpb4e2a6ebcar73:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lpb4e2a6ebcar74:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 6))) (.mul (2) (.v 2))) (.mul (5) (.v 1))) (.k 2))
private noncomputable def lpb4e2a6ebcar75:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 6) (.v 2))
private noncomputable def lpb4e2a6ebcar76:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lpb4e2a6ebcar77:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def lpb4e2a6ebcar78:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 6)) (.v 3)))
private noncomputable def lpb4e2a6ebcar79:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 4)) (.v 1)))
private noncomputable def lpb4e2a6ebcar80:FQ.R:=.le (.v 7) (.k 27)
private noncomputable def lpb4e2a6ebcar81:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def lpb4e2a6ebcar82:FQ.R:=.le (.v 1) (.add (.k 1) (.sub (.v 1) (.v 2)))
private noncomputable def lpb4e2a6ebcar83:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lpb4e2a6ebcar84:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpb4e2a6ebcar85:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lpb4e2a6ebcar86:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lpb4e2a6ebcar87:FQ.R:=.le (.add (.k 47) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar88:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 5))
private noncomputable def lpb4e2a6ebcar89:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lpb4e2a6ebcar90:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.v 5))
private noncomputable def lpb4e2a6ebcar91:FQ.R:=.le (.mul (5) (.v 4)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpb4e2a6ebcar92:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpb4e2a6ebcar93:FQ.R:=.le (.sub (.v 5) (.v 0)) (.mul (2) (.k 13))
private noncomputable def lpb4e2a6ebcar94:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lpb4e2a6ebcar95:FQ.R:=.le (.v 5) (.k 26)
private noncomputable def lpb4e2a6ebcar96:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lpb4e2a6ebcar97:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lpb4e2a6ebcar98:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lpb4e2a6ebcar99:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lpb4e2a6ebcar100:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lpb4e2a6ebcar101:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lpb4e2a6ebcar102:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lpb4e2a6ebcar103:FQ.R:=.le (.mul (2) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (32) (.k 2))
private noncomputable def lpb4e2a6ebcar104:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 4)
private noncomputable def lpb4e2a6ebcar105:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 7))
private noncomputable def lpb4e2a6ebcar106:FQ.R:=.le (.mul (5) (.v 5)) (.add (.add (.sub (.add (.mul (4) (.v 6)) (.mul (4) (.v 7))) (.mul (2) (.v 4))) (.mul (5) (.v 3))) (.k 2))
private noncomputable def lpb4e2a6ebcar107:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def lpb4e2a6ebcar108:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lpb4e2a6ebcar109:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def lpb4e2a6ebcar110:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 1))
private noncomputable def lpb4e2a6ebcar111:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 7)) (.v 5)))
private noncomputable def lpb4e2a6ebcar112:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 7) (.v 4))
private noncomputable def lpb4e2a6ebcar113:FQ.R:=.le (.v 8) (.k 23)
private noncomputable def lpb4e2a6ebcar114:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul (2) (.k 3))
private noncomputable def lpb4e2a6ebcar115:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lpb4e2a6ebcar116:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 5)
private noncomputable def lpb4e2a6ebcar117:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lpb4e2a6ebcar118:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lpb4e2a6ebcar119:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def lpb4e2a6ebcar120:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 4)
private noncomputable def lpb4e2a6ebcar121:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def lpb4e2a6ebcar122:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 0)) (.v 4))
private noncomputable def lpb4e2a6ebcar123:FQ.R:=.le (.mul (5) (.v 2)) (.add (.add (.sub (.add (.mul (4) (.v 3)) (.mul (4) (.v 4))) (.mul (2) (.v 5))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lpb4e2a6ebcar124:FQ.R:=.eq (.v 3) (.k 32)
private noncomputable def lpb4e2a6ebcar125:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 4)) (.v 2)))
private noncomputable def lpb4e2a6ebcar126:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 5)) (.v 7)) (.mul (2) (.v 6)))
private noncomputable def lpb4e2a6ebcar127:FQ.R:=.le (.v 8) (.k 27)
private noncomputable def lpb4e2a6ebcar128:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def lpb4e2a6ebcar129:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 8) (.v 5)) (.v 3)))
private noncomputable def lpb4e2a6ebcar130:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lpb4e2a6ebcar131:FQ.R:=.le (.add (.v 1) (.mul (3) (.v 6))) (.v 7)
private noncomputable def lpb4e2a6ebcar132:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def lpb4e2a6ebcar133:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 8)) (.v 7)) (.v 9))
private noncomputable def lpb4e2a6ebcar134:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lpb4e2a6ebcar135:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 6))) (.mul (4) (.k 0))
private noncomputable def lpb4e2a6ebcar136:FQ.R:=.le (.sub (.v 9) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lpb4e2a6ebcar137:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 9)) (.v 5))) (.mul (32) (.k 2))
private noncomputable def lpb4e2a6ebcar138:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10294349236) (.sub (.v 0) (.v 1))) (.mul (10084998224) (.v 1))) (.mul (-13488416163) (.v 2))) (.mul (3762856702) (.v 3))) (.mul (3930443816) (.sub (.v 4) (.v 5)))) (.mul (-6310365163) (.v 6))) (.mul (-4633308661) (.sub (.v 7) (.v 5)))) (.mul (5698783) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1573317203) (.v 11))) (.mul (139567346) (.v 12))) (.mul (7341867796) (.v 10))) (.k 0)
private noncomputable def lpb4e2a6ebcar139:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lpb4e2a6ebcar140:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lpb4e2a6ebcar141:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpb4e2a6ebcar142:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lpb4e2a6ebcar143:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lpb4e2a6ebcar144:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lpb4e2a6ebcar145:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lpb4e2a6ebcar146:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lpb4e2a6ebcar147:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lpb4e2a6ebcar148:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lpb4e2a6ebcar149:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lpb4e2a6ebcar150:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lpb4e2a6ebcar151:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lpb4e2a6ebcar152:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lpb4e2a6ebcar153:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lpb4e2a6ebcar154:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lpb4e2a6ebcar155:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lpb4e2a6ebcar156:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lpb4e2a6ebcar157:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb4e2a6ebcar158:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar159:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lpb4e2a6ebcar160:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpb4e2a6ebcar161:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lpb4e2a6ebcar162:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lpb4e2a6ebcar163:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lpb4e2a6ebcar164:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lpb4e2a6ebcar165:FQ.R:=.le (.k 32) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb4e2a6ebcar166:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lpb4e2a6ebcar167:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lpb4e2a6ebcar168:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (10294349236) (.sub (.v 0) (.v 1))) (.mul (10084998224) (.v 1))) (.mul (-13488416163) (.v 2))) (.mul (3762856702) (.v 3))) (.mul (3930443816) (.sub (.v 4) (.v 5)))) (.mul (-6310365163) (.v 6))) (.mul (-4633308661) (.sub (.v 7) (.v 5)))) (.mul (5698783) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (1573317203) (.v 11))) (.mul (10722549372) (.v 6))) (.mul (139567346) (.v 12))) (.mul (7341867796) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lpb4e2a6ebcar169:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def lpb4e2a6ebcar170:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lpb4e2a6ebcar171:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lpb4e2a6ebcar172:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lpb4e2a6ebcar173:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lpb4e2a6ebcar174:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def lpb4e2a6ebcar175:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lpb4e2a6ebcar176:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lpb4e2a6ebcar177:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar178:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 11)
private noncomputable def lpb4e2a6ebcar179:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lpb4e2a6ebcar180:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lpb4e2a6ebcar181:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lpb4e2a6ebcar182:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb4e2a6ebcar183:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lpb4e2a6ebcar184:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lpb4e2a6ebcar185:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lpb4e2a6ebcar186:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpb4e2a6ebcar187:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lpb4e2a6ebcar188:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def lpb4e2a6ebcar189:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lpb4e2a6ebcar190:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lpb4e2a6ebcar191:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lpb4e2a6ebcar192:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lpb4e2a6ebcar193:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 2))
private noncomputable def lpb4e2a6ebcar194:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lpb4e2a6ebcar195:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lpb4e2a6ebcar196:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb4e2a6ebcar197:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar198:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 3))
private noncomputable def lpb4e2a6ebcar199:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb4e2a6ebcar200:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar201:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 4)
private noncomputable def lpb4e2a6ebcar202:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 5))
private noncomputable def lpb4e2a6ebcar203:FQ.R:=.le (.v 7) (.k 48)
private noncomputable def lpb4e2a6ebcar204:FQ.R:=.le (.mul (2) (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpb4e2a6ebcar205:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 7)
private noncomputable def lpb4e2a6ebcar206:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lpb4e2a6ebcar207:FQ.R:=.le (.v 3) (.k 24)
private noncomputable def lpb4e2a6ebcar208:FQ.R:=.le (.add (.k 24) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar209:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lpb4e2a6ebcar210:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lpb4e2a6ebcar211:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lpb4e2a6ebcar212:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lpb4e2a6ebcar213:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lpb4e2a6ebcar214:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 1))
private noncomputable def lpb4e2a6ebcar215:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def lpb4e2a6ebcar216:FQ.R:=.le (.mul (32) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lpb4e2a6ebcar217:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lpb4e2a6ebcar218:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lpb4e2a6ebcar219:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar220:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb4e2a6ebcar221:FQ.R:=.le (.v 12) (.k 79)
private noncomputable def lpb4e2a6ebcar222:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lpb4e2a6ebcar223:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 12)
private noncomputable def lpb4e2a6ebcar224:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lpb4e2a6ebcar225:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpb4e2a6ebcar226:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 13))
private noncomputable def lpb4e2a6ebcar227:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lpb4e2a6ebcar228:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lpb4e2a6ebcar229:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpb4e2a6ebcar230:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lpb4e2a6ebcar231:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lpb4e2a6ebcar232:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lpb4e2a6ebcar233:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def lpb4e2a6ebcar234:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def lpb4e2a6ebcar235:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 12))
private noncomputable def lpb4e2a6ebcar236:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 4))
private noncomputable def lpb4e2a6ebcar237:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpb4e2a6ebcar238:FQ.R:=.le (.v 12) (.k 12)
private noncomputable def lpb4e2a6ebcar239:FQ.R:=.le (.v 7) (.k 47)
private noncomputable def lpb4e2a6ebcar240:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 6))
private noncomputable def lpb4e2a6ebcar241:FQ.R:=.le (.mul (2) (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lpb4e2a6ebcar242:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 12)
private noncomputable def lpb4e2a6ebcar243:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 4)
private noncomputable def lpb4e2a6ebcar244:FQ.R:=.eq (.v 13) (.mul (2) (.k 32))
private noncomputable def lpb4e2a6ebcar245:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lpb4e2a6ebcar246:FQ.R:=.eq (.v 13) (.mul (3) (.k 32))
private noncomputable def lpb4e2a6ebcar247:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lpb4e2a6ebcar248:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
@[reducible] private noncomputable def lpb4e2a6ebcac0:List FQ.C:=[⟨[lpb4e2a6ebcar0,lpb4e2a6ebcar1],[1,1]⟩,⟨[lpb4e2a6ebcar1,lpb4e2a6ebcar0],[1,1]⟩,⟨[lpb4e2a6ebcar0,lpb4e2a6ebcar2],[1,1]⟩]
private theorem lpb4e2a6ebcak0:FQ.allOk 1 lpb4e2a6ebcac0=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac1:List FQ.C:=[⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar4,lpb4e2a6ebcar5],[1,1,1]⟩,⟨[lpb4e2a6ebcar6,lpb4e2a6ebcar0,lpb4e2a6ebcar7],[1,1,1]⟩]
private theorem lpb4e2a6ebcak1:FQ.allOk 2 lpb4e2a6ebcac1=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac2:List FQ.C:=[⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar9,lpb4e2a6ebcar10,lpb4e2a6ebcar11],[3,1,1,2]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar9,lpb4e2a6ebcar12,lpb4e2a6ebcar13],[2,1,1,3]⟩]
private theorem lpb4e2a6ebcak2:FQ.allOk 3 lpb4e2a6ebcac2=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac3:List FQ.C:=[⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar14,lpb4e2a6ebcar15,lpb4e2a6ebcar16,lpb4e2a6ebcar17],[3,2,1,1,2]⟩]
private theorem lpb4e2a6ebcak3:FQ.allOk 4 lpb4e2a6ebcac3=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac4:List FQ.C:=[⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar18,lpb4e2a6ebcar19,lpb4e2a6ebcar20,lpb4e2a6ebcar21,lpb4e2a6ebcar22],[4,1,3,2,2,1]⟩]
private theorem lpb4e2a6ebcak4:FQ.allOk 5 lpb4e2a6ebcac4=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac5:List FQ.C:=[⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar23,lpb4e2a6ebcar24,lpb4e2a6ebcar25,lpb4e2a6ebcar26,lpb4e2a6ebcar27,lpb4e2a6ebcar28],[4,2,4,-2,2,4,1]⟩]
private theorem lpb4e2a6ebcak5:FQ.allOk 6 lpb4e2a6ebcac5=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac6:List FQ.C:=[⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar23,lpb4e2a6ebcar24,lpb4e2a6ebcar29,lpb4e2a6ebcar30,lpb4e2a6ebcar31,lpb4e2a6ebcar32,lpb4e2a6ebcar33],[80,24,34,7,-3,3,51,12]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar34,lpb4e2a6ebcar24,lpb4e2a6ebcar35,lpb4e2a6ebcar36,lpb4e2a6ebcar37,lpb4e2a6ebcar38,lpb4e2a6ebcar39],[6,4,2,2,2,3,3,3]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar34,lpb4e2a6ebcar40,lpb4e2a6ebcar41,lpb4e2a6ebcar42,lpb4e2a6ebcar43,lpb4e2a6ebcar44,lpb4e2a6ebcar45],[10,4,6,2,8,2,10,5]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar34,lpb4e2a6ebcar40,lpb4e2a6ebcar41,lpb4e2a6ebcar42,lpb4e2a6ebcar46,lpb4e2a6ebcar47,lpb4e2a6ebcar45],[10,4,6,2,8,2,10,5]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar18,lpb4e2a6ebcar48,lpb4e2a6ebcar20,lpb4e2a6ebcar21,lpb4e2a6ebcar49,lpb4e2a6ebcar50,lpb4e2a6ebcar51],[8,3,9,6,6,4,1,3]⟩,⟨[lpb4e2a6ebcar52,lpb4e2a6ebcar53,lpb4e2a6ebcar54,lpb4e2a6ebcar55,lpb4e2a6ebcar56,lpb4e2a6ebcar57,lpb4e2a6ebcar58,lpb4e2a6ebcar59],[2,8,2,5,2,10,6,2]⟩]
private theorem lpb4e2a6ebcak6:FQ.allOk 7 lpb4e2a6ebcac6=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac7:List FQ.C:=[⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar60,lpb4e2a6ebcar61,lpb4e2a6ebcar62,lpb4e2a6ebcar63,lpb4e2a6ebcar64,lpb4e2a6ebcar65,lpb4e2a6ebcar66,lpb4e2a6ebcar44],[12,6,8,6,2,4,9,9,16]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar60,lpb4e2a6ebcar61,lpb4e2a6ebcar67,lpb4e2a6ebcar68,lpb4e2a6ebcar69,lpb4e2a6ebcar70,lpb4e2a6ebcar71,lpb4e2a6ebcar72],[2,2,4,-2,3,3,2,4,1]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar40,lpb4e2a6ebcar73,lpb4e2a6ebcar74,lpb4e2a6ebcar75,lpb4e2a6ebcar42,lpb4e2a6ebcar76,lpb4e2a6ebcar77,lpb4e2a6ebcar78],[5,5,1,1,3,6,1,6,3]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar18,lpb4e2a6ebcar48,lpb4e2a6ebcar20,lpb4e2a6ebcar49,lpb4e2a6ebcar79,lpb4e2a6ebcar50,lpb4e2a6ebcar80,lpb4e2a6ebcar81],[8,6,12,12,4,3,4,6,6]⟩,⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar82,lpb4e2a6ebcar83,lpb4e2a6ebcar84,lpb4e2a6ebcar42,lpb4e2a6ebcar85,lpb4e2a6ebcar86,lpb4e2a6ebcar87,lpb4e2a6ebcar88],[11,8,8,2,24,5,5,18,8]⟩,⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar89,lpb4e2a6ebcar61,lpb4e2a6ebcar90,lpb4e2a6ebcar91,lpb4e2a6ebcar85,lpb4e2a6ebcar86,lpb4e2a6ebcar92,lpb4e2a6ebcar93],[29,10,12,-10,2,5,5,10,18]⟩,⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar89,lpb4e2a6ebcar61,lpb4e2a6ebcar90,lpb4e2a6ebcar91,lpb4e2a6ebcar85,lpb4e2a6ebcar86,lpb4e2a6ebcar94,lpb4e2a6ebcar95],[11,10,12,-10,2,5,5,10,18]⟩]
private theorem lpb4e2a6ebcak7:FQ.allOk 8 lpb4e2a6ebcac7=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac8:List FQ.C:=[⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar23,lpb4e2a6ebcar96,lpb4e2a6ebcar97,lpb4e2a6ebcar98,lpb4e2a6ebcar99,lpb4e2a6ebcar100,lpb4e2a6ebcar101,lpb4e2a6ebcar102,lpb4e2a6ebcar103],[5,7,3,3,1,1,6,-3,5,1]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar82,lpb4e2a6ebcar104,lpb4e2a6ebcar105,lpb4e2a6ebcar106,lpb4e2a6ebcar107,lpb4e2a6ebcar108,lpb4e2a6ebcar109,lpb4e2a6ebcar110,lpb4e2a6ebcar111],[5,1,5,1,1,6,3,6,1,3]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar82,lpb4e2a6ebcar104,lpb4e2a6ebcar105,lpb4e2a6ebcar106,lpb4e2a6ebcar107,lpb4e2a6ebcar112,lpb4e2a6ebcar113,lpb4e2a6ebcar114,lpb4e2a6ebcar111],[5,1,5,1,1,6,3,6,1,3]⟩,⟨[lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar115,lpb4e2a6ebcar116,lpb4e2a6ebcar117,lpb4e2a6ebcar107,lpb4e2a6ebcar118,lpb4e2a6ebcar119,lpb4e2a6ebcar120,lpb4e2a6ebcar54],[7,1,1,3,2,4,2,1,5,3]⟩,⟨[lpb4e2a6ebcar121,lpb4e2a6ebcar122,lpb4e2a6ebcar123,lpb4e2a6ebcar124,lpb4e2a6ebcar85,lpb4e2a6ebcar125,lpb4e2a6ebcar126,lpb4e2a6ebcar127,lpb4e2a6ebcar128,lpb4e2a6ebcar49],[6,-6,12,36,8,27,8,54,6,44]⟩,⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar89,lpb4e2a6ebcar83,lpb4e2a6ebcar84,lpb4e2a6ebcar42,lpb4e2a6ebcar85,lpb4e2a6ebcar129,lpb4e2a6ebcar86,lpb4e2a6ebcar94,lpb4e2a6ebcar127],[22,2,-2,4,12,10,9,10,2,18]⟩]
private theorem lpb4e2a6ebcak8:FQ.allOk 9 lpb4e2a6ebcac8=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac9:List FQ.C:=[⟨[lpb4e2a6ebcar8,lpb4e2a6ebcar23,lpb4e2a6ebcar96,lpb4e2a6ebcar97,lpb4e2a6ebcar130,lpb4e2a6ebcar131,lpb4e2a6ebcar132,lpb4e2a6ebcar133,lpb4e2a6ebcar134,lpb4e2a6ebcar135,lpb4e2a6ebcar136,lpb4e2a6ebcar137],[10,20,6,2,2,6,12,-6,9,9,10,2]⟩]
private theorem lpb4e2a6ebcak9:FQ.allOk 11 lpb4e2a6ebcac9=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac10:List FQ.C:=[⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar145,lpb4e2a6ebcar146,lpb4e2a6ebcar147,lpb4e2a6ebcar148,lpb4e2a6ebcar134],[4,6293268812,7592735492,7592739492,1928466662,2765870710,558269384,2765869116,797,22794335,25241460652,22794335,-9519685388,29413061448]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar150,lpb4e2a6ebcar148,lpb4e2a6ebcar85],[2,3146634406,16439892407,3796369746,964233331,1382935355,279134692,14706530724,26624395210,11397566,12620730326,-4759842694,12643524661]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar151,lpb4e2a6ebcar146,lpb4e2a6ebcar152,lpb4e2a6ebcar153,lpb4e2a6ebcar154,lpb4e2a6ebcar155],[1,1573317203,13821344326,209351012,139567346,7353265362,691467279,5698783,2379921347,8696364086,3349853461,5698783,4283804003,4765920270]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar156,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar151,lpb4e2a6ebcar148,lpb4e2a6ebcar153,lpb4e2a6ebcar157],[3,4719951609,5711648577,12615030137,7762413544,8390466580,418702038,22059796086,2074401837,17096349,6903382169,5475266705,17096349,6316064743]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar146,lpb4e2a6ebcar147,lpb4e2a6ebcar148,lpb4e2a6ebcar158,lpb4e2a6ebcar159],[8,12586537624,7592731492,60563578,1735371674,1116538768,58826122896,5531738232,1943773543,50482921304,9536513035,-19039370776,7592739492,1898183279]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar156,lpb4e2a6ebcar3,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar146,lpb4e2a6ebcar148,lpb4e2a6ebcar160],[1,1573317203,22794335,1898183873,1898184873,493513833,702864845,139567346,7353265362,691467279,6287570828,-2357127012,5698783]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar146,lpb4e2a6ebcar147,lpb4e2a6ebcar148,lpb4e2a6ebcar158,lpb4e2a6ebcar161,lpb4e2a6ebcar159],[496,780365332688,22736770566,126574872518,54039940632,3647219619552,342967770384,186950360221,3091977463388,657700208725,-838768070972,1078168367864,7592731492,184123763853]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar156,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar146,lpb4e2a6ebcar147,lpb4e2a6ebcar148,lpb4e2a6ebcar158,lpb4e2a6ebcar160],[2,3146634406,1943773543,1898182873,987027666,1405729690,279134692,14706530724,1382934558,10676956783,1898184873,-2816069151,1898184873,11397566]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar151,lpb4e2a6ebcar146,lpb4e2a6ebcar148,lpb4e2a6ebcar158,lpb4e2a6ebcar162],[47,73945908541,174900732793,60623126069,70462623633,2763299110,345603472014,32498962113,267842801,47186696640,239909550641,20748631751,132604972519,1898183076]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar164,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar146,lpb4e2a6ebcar147,lpb4e2a6ebcar165],[1,1573317203,220719852,2604485849,570403889,779754901,95423535,7353265362,44143811,691467279,5698783,6486941204,49842594,1278248694]⟩,⟨[lpb4e2a6ebcar138,lpb4e2a6ebcar139,lpb4e2a6ebcar156,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar151,lpb4e2a6ebcar166,lpb4e2a6ebcar167],[3,4719951609,12050508452,6287567828,7768112327,8396165363,418702038,22059796086,2074401837,17096349,6880587037,6287570828,5895665724]⟩]
private theorem lpb4e2a6ebcak10:FQ.allOk 13 lpb4e2a6ebcac10=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac11:List FQ.C:=[⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar98,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar170,lpb4e2a6ebcar13],[1,1573317203,4412184209,1898183873,1178563506,1672077339,1881428351,139567346,7353265362,691467279,5698783,200,2751880310,5962702759]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar81,lpb4e2a6ebcar173,lpb4e2a6ebcar174,lpb4e2a6ebcar175],[1,1573317203,14497182433,209351012,139567346,7353265362,691467279,5698783,200,4412184209,5503760620,9076231954,3930443816,4633308661]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar176,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar170,lpb4e2a6ebcar177],[1,1573317203,8667495094,493513833,702864845,139567346,7353265362,6956239853,6264772574,5698783,200,4412184209,3930443816,2357127012]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar156,lpb4e2a6ebcar140,lpb4e2a6ebcar171,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar178,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar180,lpb4e2a6ebcar181,lpb4e2a6ebcar182,lpb4e2a6ebcar134,lpb4e2a6ebcar183],[1,19048257928,56788432578,209351012,2087140739,5698783,1573317203,177643943,5987371169,697836730,16072369393,18170907698,4672775271,4841053134,139567346]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar156,lpb4e2a6ebcar140,lpb4e2a6ebcar184,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar178,lpb4e2a6ebcar179,lpb4e2a6ebcar180,lpb4e2a6ebcar181,lpb4e2a6ebcar182,lpb4e2a6ebcar185,lpb4e2a6ebcar186],[2,15463839583,62368247687,6671183190,418702024,14706530724,1382934558,11397566,3146634406,1573317403,20624063220,24643495887,6554203622,177643943,139567346]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar184,lpb4e2a6ebcar171,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar187,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar190,lpb4e2a6ebcar191,lpb4e2a6ebcar182],[1,1573317203,5981672386,209351012,7506743777,5698783,5355556870,16770206123,12118184566,9637995392,139567346,4796942258,10465577809,8378437070,4672775271]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar192,lpb4e2a6ebcar145,lpb4e2a6ebcar169,lpb4e2a6ebcar179,lpb4e2a6ebcar134,lpb4e2a6ebcar189,lpb4e2a6ebcar193],[5,7866586015,22060921045,3203348537,3231847452,15042710821,16089465881,697836730,6316064743,28493915,12575142656,-6287570828,47969092122,11202765312,6682324126]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar176,lpb4e2a6ebcar194,lpb4e2a6ebcar169,lpb4e2a6ebcar179,lpb4e2a6ebcar134,lpb4e2a6ebcar189,lpb4e2a6ebcar160,lpb4e2a6ebcar193],[5,7866586015,22060921045,3203348537,15042710821,16089465881,697836730,3084217291,6287570828,12575142656,-6287570828,40037103653,3270776843,6316064743,6682324126]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar171,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar196,lpb4e2a6ebcar182],[1,1573317203,6681210180,209351012,7506743777,5698783,5981672386,703535513,3213334122,14260407314,9637995392,139567346,4796942258,1126193383,4672775271]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar197,lpb4e2a6ebcar198,lpb4e2a6ebcar193],[4,6293268812,20440083756,40339992896,837404048,53953664652,4197076610,6988423530,13976846260,50515326340,558269384,31151113804,60092400962,4174281478,11355099397]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar197,lpb4e2a6ebcar193],[2,3146634406,10220041878,8065854038,3755579454,4174281478,10279706414,11397566,1407071026,2814141652,16909100214,279134692,7226993946,19610496786,4633979329]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar171,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar199,lpb4e2a6ebcar182],[1,1573317203,6681210180,209351012,7506743777,5698783,5981672386,703535513,3213334122,14260407314,9637995392,139567346,4796942258,1126193383,4672775271]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar200,lpb4e2a6ebcar201,lpb4e2a6ebcar202],[1,1573317203,5110020939,10084998224,209351012,13488416163,6726818851,7424655581,14849310962,12628831585,139567346,7787778451,9345550542,11355099397,6721120068]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar141,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar200,lpb4e2a6ebcar203,lpb4e2a6ebcar193],[2,3146634406,10220041878,19332592400,418702024,25302024230,11397566,1407071026,2814141652,24420259122,279134692,14738152854,27121655694,3755579454,4633979329]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar176,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar183,lpb4e2a6ebcar189,lpb4e2a6ebcar201,lpb4e2a6ebcar203,lpb4e2a6ebcar204,lpb4e2a6ebcar182],[1,1573317203,5110020939,10084998224,209351012,13488416163,697836730,1395673260,12628831585,139567346,7787778451,13973831088,16072369393,5698783,4672775271]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar145,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar189,lpb4e2a6ebcar205,lpb4e2a6ebcar206,lpb4e2a6ebcar207],[12,18879806436,225313025866,72000261001,74512473145,68385396,89124127242,8442426156,13901937987,72492601860,94062796170,12522844434,63368722264,1674808152,36878339786]⟩]
private theorem lpb4e2a6ebcak11:FQ.allOk 14 lpb4e2a6ebcac11=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac12:List FQ.C:=[⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar176,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar134,lpb4e2a6ebcar189,lpb4e2a6ebcar206,lpb4e2a6ebcar208],[4,6293268812,29708042414,33660679850,2877179579,3714583627,39095330144,22795132,2814142052,4633979329,24164200620,50901930462,23721946550,558269384,29953034914]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar209,lpb4e2a6ebcar179,lpb4e2a6ebcar210,lpb4e2a6ebcar193],[5,7866586015,25264269582,5000,21330281649,9801895053,697836730,76989990015,28493915,12575142656,3084222291,6287570828,-6287570828,36766326810,6682324126]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar172,lpb4e2a6ebcar187,lpb4e2a6ebcar179,lpb4e2a6ebcar180,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar183,lpb4e2a6ebcar210,lpb4e2a6ebcar182],[12,18879806436,62155428032,2512212144,141230964084,68385396,133935496664,8561119014,34125783198,6981374323,32027063191,162115340704,1674808152,58092637608,56073303252]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar211,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar143,lpb4e2a6ebcar212,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar213,lpb4e2a6ebcar179,lpb4e2a6ebcar214],[1,1573317203,10532479306,2099656485,4692826803,4902177815,139567346,15397998003,7353265362,5698783,4199313170,4412184209,4210711597,-2099656485,3020749464]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar143,lpb4e2a6ebcar212,lpb4e2a6ebcar192,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar215,lpb4e2a6ebcar216],[1,1573317203,12632136291,482114706,691465718,139567346,34329105249,7353265362,6310369082,5698783,12620738364,4412184209,-6310369082,12632137291,1189962633]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar184,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar143,lpb4e2a6ebcar212,lpb4e2a6ebcar144,lpb4e2a6ebcar169,lpb4e2a6ebcar209,lpb4e2a6ebcar179,lpb4e2a6ebcar193,lpb4e2a6ebcar217],[5,7866586015,5000,3084222291,21330281649,9801895053,697836730,76989990015,36766326810,28493915,12575142656,6287570828,-6287570828,6682324126,28348491873]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar218,lpb4e2a6ebcar219,lpb4e2a6ebcar13,lpb4e2a6ebcar193],[4,6293268812,17648736836,40339992896,837404048,558269384,29413061448,2765869116,22795132,1405729690,2811458580,1405729690,32178931762,53953664652,8563752477]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar179,lpb4e2a6ebcar220,lpb4e2a6ebcar188,lpb4e2a6ebcar218,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar134,lpb4e2a6ebcar183],[1,1573317203,35156221420,10084998224,209351012,2087140739,5698783,16770206123,30046200481,33540412046,16072369393,13488416163,4672775271,4841053134,139567346]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar220,lpb4e2a6ebcar188,lpb4e2a6ebcar218,lpb4e2a6ebcar182,lpb4e2a6ebcar186,lpb4e2a6ebcar221],[1,1573317203,618746200207,209351012,7353265362,691467279,5698783,632234616370,620129131643,627822432161,1240258263086,467195890073,307747911491,15293324157,30447080968]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar179,lpb4e2a6ebcar220,lpb4e2a6ebcar188,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar222,lpb4e2a6ebcar223],[2,3146634406,7418638728,20169996448,418702024,14706530724,1382934558,11397566,8396165363,6990435673,16792330326,26976832326,3762856702,8396165363,279134692]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar218,lpb4e2a6ebcar219,lpb4e2a6ebcar173,lpb4e2a6ebcar193],[4,6293268812,57988729732,837404048,558269384,29413061448,2765869116,22795132,17648736836,1405729690,2811458580,1405729690,32178931762,36304927816,8563752477]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar164,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar220,lpb4e2a6ebcar188,lpb4e2a6ebcar218,lpb4e2a6ebcar173,lpb4e2a6ebcar182],[1,1573317203,29190974854,209351012,7353265362,139567346,691467279,5698783,23432564356,10070973515,18880812801,20141946830,9931406169,-9944148193,2439697735]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar224,lpb4e2a6ebcar225,lpb4e2a6ebcar193,lpb4e2a6ebcar226],[4,6293268812,12654936045,14560595615,15397999663,558269384,29413061448,2765869116,25218675874,5016602045,-12609337537,12609337537,22795132,7872286259,12632134791]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar227,lpb4e2a6ebcar159],[1,1573317203,5131805576,10612766942,1672077339,1881428351,139567346,7353265362,691467279,2751880310,5962702759,2751880310,5503760420,6682324126,2746181527]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar169,lpb4e2a6ebcar172,lpb4e2a6ebcar193,lpb4e2a6ebcar227,lpb4e2a6ebcar160],[3,4719951609,12643536418,12575138656,7768112327,8396165363,418702038,22059796086,2074401837,600,6880587037,2751880310,6287570828,17096349]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar224,lpb4e2a6ebcar185,lpb4e2a6ebcar228,lpb4e2a6ebcar225,lpb4e2a6ebcar182,lpb4e2a6ebcar222,lpb4e2a6ebcar13],[3,4719951609,17699411758,628053036,22059796086,2074401837,14681724048,29363447496,6292598943,1881420058,209351019,17096349,9831305433,16999392743,38583828431]⟩]
private theorem lpb4e2a6ebcak12:FQ.allOk 14 lpb4e2a6ebcac12=true:=by decide +kernel
@[reducible] private noncomputable def lpb4e2a6ebcac13:List FQ.C:=[⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar224,lpb4e2a6ebcar185,lpb4e2a6ebcar228,lpb4e2a6ebcar225,lpb4e2a6ebcar182,lpb4e2a6ebcar229],[4,6293268812,36460491821,837404048,29413061448,2765869116,38583828431,19575632064,39151263328,8390131924,25174417068,279134692,22795132,13108407244,9804580847]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar140,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar172,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar224,lpb4e2a6ebcar185,lpb4e2a6ebcar225,lpb4e2a6ebcar182,lpb4e2a6ebcar230],[3,4719951609,51446886021,28211101080,628053036,22059796086,2074401837,38630149088,20264417888,40528835176,11875292783,30046200481,17096349,14018325813,418702038]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar156,lpb4e2a6ebcar140,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar164,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar169,lpb4e2a6ebcar179,lpb4e2a6ebcar231,lpb4e2a6ebcar193],[7,11013220421,60395440923,64877747122,49808463502,51273920586,659657646,51472857534,317313776,4840270953,39891481,90883635048,-45441816824,45799022081,36834667025]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar224,lpb4e2a6ebcar232,lpb4e2a6ebcar13,lpb4e2a6ebcar225,lpb4e2a6ebcar182,lpb4e2a6ebcar222,lpb4e2a6ebcar185],[3,4719951609,17699411758,628053036,22059796086,2074401837,14681724048,29363447496,6292598943,209351019,38583828431,17096349,9831305433,16999392743,6068440438]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar187,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar232,lpb4e2a6ebcar13,lpb4e2a6ebcar225,lpb4e2a6ebcar182,lpb4e2a6ebcar9,lpb4e2a6ebcar1,lpb4e2a6ebcar190,lpb4e2a6ebcar233],[25,39332930075,183831634050,17286681975,35361052149,62915928715,110219501264,1744591825,372102240575,142469575,81927545275,5233775300,166793252772,201713841804,88637238197]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar232,lpb4e2a6ebcar13,lpb4e2a6ebcar234,lpb4e2a6ebcar217,lpb4e2a6ebcar235],[5,7866586015,16121554050,1046755060,36766326810,3457336395,28493915,-3460689735,6721120068,19963099802,348918365,74420448115,32771018110,10853475654,10692950927]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar232,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar236,lpb4e2a6ebcar217,lpb4e2a6ebcar199],[1,1573317203,9945430878,209351012,7353265362,691467279,13281022473,12583185743,25166371286,69783673,14884089623,3277101811,13275323690,24688670470,23067833181]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar164,lpb4e2a6ebcar143,lpb4e2a6ebcar194,lpb4e2a6ebcar169,lpb4e2a6ebcar179,lpb4e2a6ebcar13,lpb4e2a6ebcar237,lpb4e2a6ebcar234,lpb4e2a6ebcar217,lpb4e2a6ebcar238,lpb4e2a6ebcar239],[31,48772833293,6489881372,227951226222,10084998224,21435485649,131928756520,243687522792,-121843758296,418140901053,132105418793,197328543554,146862708703,5758410498,305816319683]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar164,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar188,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar217,lpb4e2a6ebcar238,lpb4e2a6ebcar227,lpb4e2a6ebcar240],[31,48772833293,6489881372,227951226222,10084998224,21435485649,371216106717,381301104941,762602203682,418140901053,98664271777,847336115494,5758410498,700473406791,371039444444]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar149,lpb4e2a6ebcar164,lpb4e2a6ebcar143,lpb4e2a6ebcar194,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar217,lpb4e2a6ebcar241,lpb4e2a6ebcar9,lpb4e2a6ebcar1],[1,1573317203,7353265362,139567346,691467279,557934276,-418366930,2097868089,7554738296,13488416163,2439697735,8747487733,563633059,209351012,4521578935]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar169,lpb4e2a6ebcar13,lpb4e2a6ebcar237,lpb4e2a6ebcar234,lpb4e2a6ebcar217,lpb4e2a6ebcar242,lpb4e2a6ebcar243,lpb4e2a6ebcar239],[1,1573317203,10084998224,209351012,7353265362,691467279,200,13488416163,5698783,3762856702,4412184209,139567346,3930443816,4633308661]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar3,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar217,lpb4e2a6ebcar242,lpb4e2a6ebcar227],[1,1573317203,1694531644,209351012,7353265362,691467279,5698783,5698783,1678093316,6723770630,13488416163,1881428351,8754996878,139567346,986626037]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar139,lpb4e2a6ebcar163,lpb4e2a6ebcar171,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar145,lpb4e2a6ebcar172,lpb4e2a6ebcar187,lpb4e2a6ebcar179,lpb4e2a6ebcar195,lpb4e2a6ebcar188,lpb4e2a6ebcar13,lpb4e2a6ebcar182,lpb4e2a6ebcar230],[3,4719951609,21400685540,628053036,22059796086,2074401837,17096349,26737759956,5630966915,19003507284,6261422217,40528835176,13727488533,14018325813,418702038]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar172,lpb4e2a6ebcar187,lpb4e2a6ebcar209,lpb4e2a6ebcar179,lpb4e2a6ebcar244,lpb4e2a6ebcar245],[3,457451672,20046969378,6784077276,3876439794,418702038,22059796086,2074401837,17096349,17888108277,3341162063,1767845259,8255640930,-1573318601,-4719951609]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar172,lpb4e2a6ebcar187,lpb4e2a6ebcar209,lpb4e2a6ebcar179,lpb4e2a6ebcar246,lpb4e2a6ebcar247],[3,457451672,20046969378,6784077276,3876439794,418702038,22059796086,2074401837,17096349,17888108277,3341162063,1767845259,8255640930,-1398,1573317203]⟩,⟨[lpb4e2a6ebcar168,lpb4e2a6ebcar163,lpb4e2a6ebcar3,lpb4e2a6ebcar23,lpb4e2a6ebcar141,lpb4e2a6ebcar142,lpb4e2a6ebcar149,lpb4e2a6ebcar143,lpb4e2a6ebcar144,lpb4e2a6ebcar178,lpb4e2a6ebcar172,lpb4e2a6ebcar187,lpb4e2a6ebcar179,lpb4e2a6ebcar180,lpb4e2a6ebcar248],[3,11064523226,9439897824,5016232017,5644285053,418702038,22059796086,2074401837,17096349,3146633008,3745346205,1573316804,4719950412,3535690518,1573318601]⟩]
private theorem lpb4e2a6ebcak13:FQ.allOk 14 lpb4e2a6ebcac13=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofE3263x48tr7:EvenRules53 32 ⟨10294349236,10084998224,-13488416163,3762856702,3930443816,-6310365163,-4633308661,5698783,1573317203,10722549372,139567346,7341867796,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un yn ezr d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay ez d0x0 d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un erz d0x0 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 6 ζ h.q.hc h.b0 h.so h.pay.pos h.pay.pole.1 un ay erz az d0x0 d1x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un erz az d0x0 d1x1 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 8 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un ay ez erz d0x0 d1x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 h.pay.floor un ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lpb4e2a6ebcak10 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 un yn hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn hg ie d0x0 d1x0 d1x2 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 2 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv yn hg ie hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact False.elim (FQ.f9 lpb4e2a6ebcak8 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0)
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 3 ζ h.q.he.2 h.q.hv.1 h.bi un yn cm hg ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 4 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 un yn cm high.eq high.w2 d0x0 d1x0 d2x2 d2x3
    ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 0 h.q.he.2 h.q.ha hg lm high.eq high.w2 d0x0 d2x1)
    ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d2x1)
    ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x0 d2x1)
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases splitGap53 h.modT (by decide) (0) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
      ·rcases step53 r (22) with d5x0|d5x0
       ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 0 h.q.hv.1 av hg ie lm d0x0 d2x0 d3x0 d5x0)
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact False.elim (FQ.f11 lpb4e2a6ebcak9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so av hg high.eq d2x0 d3x0 d4x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 5 ζ h.q.hc h.q.hv.2 h.bi uv ay lm high.eq d1x0 d2x0 d2x1 d3x0 d4x0 d5x0 d6x0
      ·rcases step53 k (22) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos av ay hg high.eq d2x0 d3x0 d7x0
         ·exact False.elim (FQ.f9 lpb4e2a6ebcak8 1 h.q.hv.1 ay ie high.eq high.w5 d1x0 d4x0 d5x0 d6x0 d7x0)
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos uv ya hg high.eq d2x0 d3x0 d6x0 d7x0
         ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d4x0 d5x0 d7x0)
       ·rcases splitGap53 h.q.hp (by decide) (12) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact False.elim (FQ.f6 lpb4e2a6ebcak5 0 h.q.he.2 h.q.ha hg high.eq d5x0 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 8 ζ h.q.hc h.q.he.1 h.bi uv ay ie high.eq high.w5 d1x0 d2x0 d2x1 d3x0 d4x0 d7x0
        ·rcases step53 k (23) with d7x0|d7x0
         ·rcases h.cash67 with d8x0|⟨d8x0,d8x1⟩
          ·exact False.elim (FQ.f1 lpb4e2a6ebcak0 0 d2x0 d8x0)
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d1x0 d2x0 d2x1 d3x0 d5x0 d9x0 d10x0
            ·exact False.elim (FQ.f9 lpb4e2a6ebcak8 2 h.q.hv.1 ay ie high.eq high.w5 d1x0 d6x0 d7x0 d9x0 d10x0)
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so uv ay high.eq d1x0 d2x0 d2x1 d3x0 d5x0 d10x0
            ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 3 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d6x0 d7x0 d10x0)
         ·rcases step53 r (27) with d8x0|d8x0
          ·rcases splitGap53 h.q.hp (by decide) (13) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 1 h.q.hv.1 av hg high.eq d2x0 d3x0 d7x0 d8x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 11 ζ h.q.hc h.q.he.1 h.bi uv ay ie high.eq high.w5 d1x0 d2x0 d2x1 d3x0 d6x0 d10x0
           ·exact False.elim (FQ.f2 lpb4e2a6ebcak1 0 h.q.he.1 d8x0 d9x0)
          ·rcases step53 w (48) with d9x0|d9x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv ay high.eq d1x0 d2x0 d2x1 d3x0 d7x0 d8x0 d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 13 ζ h.q.hc h.q.he.1 h.q.hi h.so uv ay high.eq d1x0 d2x0 d2x1 d3x0 d7x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi uv high.eq d1x0 d2x0 d2x1 d3x0 d8x0 d9x0 d10x0 d11x0
           ·rcases h.cash67 with d10x0|⟨d10x0,d10x1⟩
            ·exact False.elim (FQ.f1 lpb4e2a6ebcak0 0 d2x0 d10x0)
            ·rcases step53 k (24) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak11 15 ζ h.q.hc h.q.hv.1 h.b0 h.so ay ie high.eq high.w5 d1x0 d2x0 d3x0 d9x0 d10x1 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so uv ay high.eq high.w5 d1x0 d2x0 d3x0 d10x1 d11x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos un yn hg ie la high.eq d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 2 ζ h.q.hc h.q.hi h.bi un ay ie lm high.eq high.w2 high.w5 d1x0 d2x1 d3x0 d4x0
    ·rcases step53 k (21) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases step53 w (38) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 3 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos un ut yn hg ie hw high.eq d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos un ut av yn hg ie high.eq d5x0 d6x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exact False.elim (FQ.f9 lpb4e2a6ebcak8 3 h.q.hv.1 h.b0 h.so ie high.eq d1x0 d2x0 d4x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pos un ut yn hg la high.eq d4x0 d6x0
      ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 2 h.q.hv.1 ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0 d6x1
        ·rcases step53 p (79) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 8 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn ie high.eq d0x0 d1x0 d2x0 d5x0 d6x3 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d4x0 d5x0 d6x1 d7x0
        ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 4 h.q.hi high.eq d0x0 d1x0 d2x0 d4x0 d6x1 d6x2)
        ·exact False.elim (FQ.f5 lpb4e2a6ebcak4 0 h.q.he.1 high.eq d0x0 d1x0 d2x0 d6x1)
        ·exact False.elim (FQ.f5 lpb4e2a6ebcak4 0 h.q.he.1 high.eq d0x0 d1x0 d2x0 d6x1)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 10 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un yn ie high.eq d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 11 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 h.pay.floor un yn ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f2 lpb4e2a6ebcak1 1 ay d2x1 d3x0)
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (13) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 12 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 un hg ie high.eq d2x1 d3x0 d4x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ay ie high.eq d1x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un hg ie d4x0 d5x0 d6x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact False.elim (FQ.f1 lpb4e2a6ebcak0 1 d2x0 d5x0)
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak12 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x1 d2x2 d2x3 d3x0 d4x0 d5x1 d6x0
        ·exact False.elim (FQ.f1 lpb4e2a6ebcak0 2 d2x1 d6x1)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 0 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ie high.eq d1x0 d2x1 d2x2 d2x3 d3x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 un ie high.eq d1x0 d2x1 d2x2 d3x0 d4x0 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 un ie high.eq d1x0 d2x1 d2x2 d3x0 d4x0 d5x3
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lpb4e2a6ebcak1 1 ay d2x1 d4x0)
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 h.pay.floor un ay hg high.eq d2x2 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact False.elim (FQ.f1 lpb4e2a6ebcak0 1 d2x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un high.eq d1x0 d2x1 d2x3 d3x0 d4x0 d5x0 d6x1 d6x2
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d7x0|d7x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (11) with d12x0|d12x0
              ·rcases step53 a (2) with d13x0|d13x0
               ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 3 h.q.hi high.eq d0x0 d1x0 d3x0 d5x0 d6x1 d8x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 4 ζ h.q.hc h.pay.pole.1 un lm high.w5 d1x0 d2x3 d3x0 d4x0 d5x0 d10x0 d11x0 d12x0 d13x0
              ·exact False.elim (FQ.f7 lpb4e2a6ebcak6 5 high.w5 d1x0 d3x0 d5x0 d6x1 d8x0 d11x0 d12x0)
             ·exact False.elim (FQ.f3 lpb4e2a6ebcak2 0 h.q.he.2 d3x0 d6x1 d11x0)
            ·exact False.elim (FQ.f4 lpb4e2a6ebcak3 0 h.q.he.2 h.bi d3x0 d6x1 d10x0)
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 i (0) with d11x0|d11x0
             ·exact False.elim (FQ.f9 lpb4e2a6ebcak8 4 ya high.eq high.w5 d1x0 d3x0 d5x0 d6x1 d8x0 d9x0 d11x0)
             ·exact False.elim (FQ.f3 lpb4e2a6ebcak2 0 h.q.he.2 d3x0 d6x1 d11x0)
            ·exact False.elim (FQ.f4 lpb4e2a6ebcak3 0 h.q.he.2 h.bi d3x0 d6x1 d10x0)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 lpb4e2a6ebcak2 1 h.q.hi d3x0 d6x1 d9x0)
           ·rcases splitGap53 h.q.hp (by decide) (12) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x3 d3x0 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d1x0 d2x3 d3x0 d5x0 d7x0 d9x0 d10x0
         ·rcases step53 k (27) with d8x0|d8x0
          ·exact False.elim (FQ.f9 lpb4e2a6ebcak8 5 h.q.he.2 ya high.eq high.w5 d1x0 d3x0 d5x0 d6x1 d7x0 d8x0)
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact False.elim (FQ.f3 lpb4e2a6ebcak2 1 h.q.hi d3x0 d6x1 d9x0)
           ·rcases step53 p (12) with d10x0|d10x0
            ·rcases step53 w (47) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 7 ζ h.q.hc h.bi h.pay.pole.1 h.pay.floor un ya hg high.eq d3x0 d7x0 d8x0 d9x0 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d12x0|d12x0
              ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 4 h.q.he.2 ay high.eq high.w5 d1x0 d3x0 d6x1 d11x0 d12x0)
              ·rcases splitGap53 h.q.hp (by decide) (13) with d13x0|d13x0
               ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 5 h.q.he.2 ya hg high.eq high.w5 d3x0 d6x1 d12x0 d13x0)
               ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 8 ζ h.q.hc h.bi h.pay.pole.1 h.pay.floor un ay high.eq d1x0 d3x0 d5x0 d9x0 d10x0 d13x0 d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 9 ζ h.q.hc h.pay.pole.1 h.pay.floor un ya high.eq high.w5 d1x0 d3x0 d5x0 d9x0 d14x0 d15x0 d16x0
                  ·exact False.elim (FQ.f3 lpb4e2a6ebcak2 0 h.q.he.2 d3x0 d6x1 d16x0)
                 ·exact False.elim (FQ.f4 lpb4e2a6ebcak3 0 h.q.he.2 h.bi d3x0 d6x1 d15x0)
            ·rcases step53 r (26) with d11x0|d11x0
             ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 6 h.q.he.2 ya hg high.eq high.w5 d3x0 d6x1 d7x0 d11x0)
             ·rcases step53 w (47) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un hg d3x0 d7x0 d8x0 d9x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d13x0|d13x0
               ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 4 h.q.he.2 ay high.eq high.w5 d1x0 d3x0 d6x1 d12x0 d13x0)
               ·rcases splitGap53 h.q.hp (by decide) (13) with d14x0|d14x0
                ·exact False.elim (FQ.f8 lpb4e2a6ebcak7 5 h.q.he.2 ya hg high.eq high.w5 d3x0 d6x1 d13x0 d14x0)
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 11 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d3x0 d5x0 d9x0 d10x0 d14x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie lm high.eq high.w5 d1x0 d3x0 d5x0 d6x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie lm high.eq high.w5 d1x0 d3x0 d5x0 d6x3
     ·exact False.elim (FQ.f1 lpb4e2a6ebcak0 2 d2x1 d3x1)
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 13 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn ie lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 14 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn ie lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lpb4e2a6ebcak13 15 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un yn cm ie lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofE3263x48tr7

section ProofsLocalPay71PriceProofE3263x90p0r1
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp60d42aa434r0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp60d42aa434r1:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def lp60d42aa434r2:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp60d42aa434r3:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp60d42aa434r4:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp60d42aa434r5:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def lp60d42aa434r6:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul (2) (.k 0))
private noncomputable def lp60d42aa434r7:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp60d42aa434r8:FQ.R:=.le (.v 1) (.v 2)
private noncomputable def lp60d42aa434r9:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def lp60d42aa434r10:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 3)) (.mul (2) (.v 2)))
private noncomputable def lp60d42aa434r11:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def lp60d42aa434r12:FQ.R:=.eq (.add (.sub (.v 1) (.v 2)) (.v 3)) (.k 0)
private noncomputable def lp60d42aa434r13:FQ.R:=.le (.add (.sub (.v 4) (.mul (2) (.v 3))) (.k 1)) (.v 1)
private noncomputable def lp60d42aa434r14:FQ.R:=.le (.add (.v 2) (.mul (2) (.v 3))) (.mul (2) (.v 4))
private noncomputable def lp60d42aa434r15:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 0))
private noncomputable def lp60d42aa434r16:FQ.R:=.eq (.v 0) (.sub (.add (.mul (2) (.v 1)) (.v 2)) (.v 3))
private noncomputable def lp60d42aa434r17:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 0)
private noncomputable def lp60d42aa434r18:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def lp60d42aa434r19:FQ.R:=.eq (.v 1) (.k 32)
private noncomputable def lp60d42aa434r20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def lp60d42aa434r21:FQ.R:=.le (.mul (2) (.add (.k 12) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def lp60d42aa434r22:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp60d42aa434r23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp60d42aa434r24:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp60d42aa434r25:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 5)
private noncomputable def lp60d42aa434r26:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 4)
private noncomputable def lp60d42aa434r27:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def lp60d42aa434r28:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp60d42aa434r29:FQ.R:=.le (.add (.v 1) (.v 0)) (.v 2)
private noncomputable def lp60d42aa434r30:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 4)))) (.add (.mul (3) (.sub (.v 5) (.v 1))) (.v 2))
private noncomputable def lp60d42aa434r31:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 3))
private noncomputable def lp60d42aa434r32:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp60d42aa434r33:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 6)) (.k 1)) (.v 2)) (.v 5)) (.k 0)
private noncomputable def lp60d42aa434r34:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp60d42aa434r35:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp60d42aa434r36:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp60d42aa434r37:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp60d42aa434r38:FQ.R:=.le (.add (.v 6) (.k 1)) (.v 5)
private noncomputable def lp60d42aa434r39:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 7)) (.v 2)) (.v 6))
private noncomputable def lp60d42aa434r40:FQ.R:=.le (.mul (2) (.add (.sub (.v 4) (.v 6)) (.v 5))) (.mul (32) (.k 2))
private noncomputable def lp60d42aa434r41:FQ.R:=.eq (.v 7) (.mul (3) (.k 32))
private noncomputable def lp60d42aa434r42:FQ.R:=.le (.mul (4) (.k 32)) (.v 7)
private noncomputable def lp60d42aa434r43:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 2)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp60d42aa434r44:FQ.R:=.le (.add (.v 5) (.k 1)) (.v 4)
private noncomputable def lp60d42aa434r45:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 5))
private noncomputable def lp60d42aa434r46:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def lp60d42aa434r47:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def lp60d42aa434r48:FQ.R:=.eq (.v 6) (.mul (2) (.k 32))
private noncomputable def lp60d42aa434r49:FQ.R:=.eq (.v 6) (.mul (3) (.k 32))
private noncomputable def lp60d42aa434r50:FQ.R:=.le (.mul (4) (.k 32)) (.v 6)
private noncomputable def lp60d42aa434r51:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp60d42aa434r52:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (32) (.k 2))
private noncomputable def lp60d42aa434r53:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def lp60d42aa434r54:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def lp60d42aa434r55:FQ.R:=.le (.sub (.v 1) (.v 2)) (.v 1)
private noncomputable def lp60d42aa434r56:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 1)) (.v 5))
private noncomputable def lp60d42aa434r57:FQ.R:=.le (.mul (5) (.v 3)) (.add (.add (.sub (.add (.mul (4) (.v 4)) (.mul (4) (.v 5))) (.mul (2) (.v 0))) (.mul (5) (.v 6))) (.k 2))
private noncomputable def lp60d42aa434r58:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 7) (.v 5)) (.v 3)))
private noncomputable def lp60d42aa434r59:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def lp60d42aa434r60:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def lp60d42aa434r61:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 8)) (.mul (2) (.v 6)))
private noncomputable def lp60d42aa434r62:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def lp60d42aa434r63:FQ.R:=.le (.v 7) (.k 27)
private noncomputable def lp60d42aa434r64:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (9593024179) (.v 1))) (.mul (-10844062929) (.v 2))) (.mul (5504357498) (.v 3))) (.mul (4902621724) (.sub (.v 4) (.v 5)))) (.mul (-10406978821) (.v 6))) (.mul (-6251455410) (.sub (.v 7) (.v 5)))) (.mul (674416943) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2095931998) (.v 11))) (.mul (203489416) (.v 12))) (.mul (200) (.v 10))) (.k 0)
private noncomputable def lp60d42aa434r65:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp60d42aa434r66:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp60d42aa434r67:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp60d42aa434r68:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp60d42aa434r69:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp60d42aa434r70:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp60d42aa434r71:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp60d42aa434r72:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp60d42aa434r73:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp60d42aa434r74:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 8)
private noncomputable def lp60d42aa434r75:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp60d42aa434r76:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp60d42aa434r77:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp60d42aa434r78:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp60d42aa434r79:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp60d42aa434r80:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def lp60d42aa434r81:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp60d42aa434r82:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def lp60d42aa434r83:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def lp60d42aa434r84:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp60d42aa434r85:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul (2) (.v 7)))
private noncomputable def lp60d42aa434r86:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 0))
private noncomputable def lp60d42aa434r87:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp60d42aa434r88:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 0))
private noncomputable def lp60d42aa434r89:FQ.R:=.le (.mul (2) (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp60d42aa434r90:FQ.R:=.le (.add (.sub (.v 8) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp60d42aa434r91:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 8))
private noncomputable def lp60d42aa434r92:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 1))
private noncomputable def lp60d42aa434r93:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp60d42aa434r94:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def lp60d42aa434r95:FQ.R:=.le (.mul (2) (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp60d42aa434r96:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 8)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 12))
private noncomputable def lp60d42aa434r97:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 8))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 8)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 12))
private noncomputable def lp60d42aa434r98:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def lp60d42aa434r99:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp60d42aa434r100:FQ.R:=.le (.k 32) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp60d42aa434r101:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp60d42aa434r102:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp60d42aa434r103:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp60d42aa434r104:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (20000003000) (.sub (.v 0) (.v 1))) (.mul (9593024179) (.v 1))) (.mul (-10844062929) (.v 2))) (.mul (5504357498) (.v 3))) (.mul (4902621724) (.sub (.v 4) (.v 5)))) (.mul (-10406978821) (.v 6))) (.mul (-6251455410) (.sub (.v 7) (.v 5)))) (.mul (674416943) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (2095931998) (.v 11))) (.mul (12569770470) (.v 6))) (.mul (203489416) (.v 12))) (.mul (200) (.v 10))) (.mul (200) (.v 13))) (.k 0)
private noncomputable def lp60d42aa434r105:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp60d42aa434r106:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp60d42aa434r107:FQ.R:=.le (.k 32) (.v 13)
private noncomputable def lp60d42aa434r108:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp60d42aa434r109:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp60d42aa434r110:FQ.R:=.le (.sub (.v 13) (.k 32)) (.v 11)
private noncomputable def lp60d42aa434r111:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp60d42aa434r112:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp60d42aa434r113:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp60d42aa434r114:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 13)) (.v 8)) (.v 4))
private noncomputable def lp60d42aa434r115:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 1))
private noncomputable def lp60d42aa434r116:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def lp60d42aa434r117:FQ.R:=.le (.mul (32) (.add (.k 1) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp60d42aa434r118:FQ.R:=.le (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.k 2))
private noncomputable def lp60d42aa434r119:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp60d42aa434r120:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp60d42aa434r121:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def lp60d42aa434r122:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def lp60d42aa434r123:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp60d42aa434r124:FQ.R:=.le (.v 4) (.k 27)
private noncomputable def lp60d42aa434r125:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 4)
private noncomputable def lp60d42aa434r126:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp60d42aa434r127:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 12))
private noncomputable def lp60d42aa434r128:FQ.R:=.eq (.v 13) (.mul (2) (.k 32))
private noncomputable def lp60d42aa434r129:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def lp60d42aa434r130:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def lp60d42aa434r131:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 13))
private noncomputable def lp60d42aa434r132:FQ.R:=.le (.v 7) (.k 39)
private noncomputable def lp60d42aa434r133:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp60d42aa434r134:FQ.R:=.le (.add (.k 39) (.k 1)) (.v 7)
private noncomputable def lp60d42aa434r135:FQ.R:=.le (.mul (2) (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp60d42aa434r136:FQ.R:=.eq (.v 13) (.k 32)
private noncomputable def lp60d42aa434r137:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def lp60d42aa434r138:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp60d42aa434r139:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 13)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp60d42aa434r140:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 13)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp60d42aa434r141:FQ.R:=.le (.mul (32) (.add (.k 2) (.k 1))) (.mul (2) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp60d42aa434r142:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 12)
private noncomputable def lp60d42aa434r143:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 12)
private noncomputable def lp60d42aa434r144:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def lp60d42aa434r145:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp60d42aa434r146:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp60d42aa434r147:FQ.R:=.le (.v 12) (.k 53)
private noncomputable def lp60d42aa434r148:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp60d42aa434r149:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp60d42aa434r150:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def lp60d42aa434r151:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 12)
private noncomputable def lp60d42aa434r152:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp60d42aa434r153:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp60d42aa434r154:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul (2) (.v 12))
private noncomputable def lp60d42aa434r155:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 12)
private noncomputable def lp60d42aa434r156:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 8)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 8))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 12))
private noncomputable def lp60d42aa434r157:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lp60d42aa434r158:FQ.R:=.le (.v 3) (.k 27)
private noncomputable def lp60d42aa434r159:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp60d42aa434r160:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul (2) (.k 4))
private noncomputable def lp60d42aa434r161:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def lp60d42aa434r162:FQ.R:=.le (.mul (2) (.add (.k 4) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def lp60d42aa434r163:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp60d42aa434r164:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lp60d42aa434r165:FQ.R:=.eq (.v 13) (.mul (3) (.k 32))
private noncomputable def lp60d42aa434r166:FQ.R:=.le (.mul (2) (.v 13)) (.mul (3) (.v 11))
private noncomputable def lp60d42aa434r167:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
@[reducible] private noncomputable def lp60d42aa434c0:List FQ.C:=[⟨[lp60d42aa434r0,lp60d42aa434r1],[1,1]⟩,⟨[lp60d42aa434r0,lp60d42aa434r2],[1,1]⟩,⟨[lp60d42aa434r2,lp60d42aa434r0],[1,1]⟩]
private theorem lp60d42aa434k0:FQ.allOk 1 lp60d42aa434c0=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c1:List FQ.C:=[⟨[lp60d42aa434r0,lp60d42aa434r3,lp60d42aa434r4],[1,2,1]⟩,⟨[lp60d42aa434r5,lp60d42aa434r0,lp60d42aa434r6],[1,1,1]⟩]
private theorem lp60d42aa434k1:FQ.allOk 2 lp60d42aa434c1=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c2:List FQ.C:=[⟨[lp60d42aa434r7,lp60d42aa434r8,lp60d42aa434r9,lp60d42aa434r10,lp60d42aa434r11],[3,2,1,1,2]⟩]
private theorem lp60d42aa434k2:FQ.allOk 4 lp60d42aa434c2=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c3:List FQ.C:=[⟨[lp60d42aa434r7,lp60d42aa434r12,lp60d42aa434r13,lp60d42aa434r14,lp60d42aa434r15],[1,2,2,1,1]⟩,⟨[lp60d42aa434r16,lp60d42aa434r17,lp60d42aa434r18,lp60d42aa434r19,lp60d42aa434r20,lp60d42aa434r21],[1,1,1,2,1,1]⟩]
private theorem lp60d42aa434k3:FQ.allOk 5 lp60d42aa434c3=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c4:List FQ.C:=[⟨[lp60d42aa434r22,lp60d42aa434r23,lp60d42aa434r24,lp60d42aa434r25,lp60d42aa434r26,lp60d42aa434r27,lp60d42aa434r28],[7,1,1,3,1,2,3]⟩]
private theorem lp60d42aa434k4:FQ.allOk 6 lp60d42aa434c4=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c5:List FQ.C:=[⟨[lp60d42aa434r22,lp60d42aa434r29,lp60d42aa434r30,lp60d42aa434r31,lp60d42aa434r32,lp60d42aa434r33],[3,3,1,2,1,2]⟩]
private theorem lp60d42aa434k5:FQ.allOk 7 lp60d42aa434c5=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c6:List FQ.C:=[⟨[lp60d42aa434r22,lp60d42aa434r34,lp60d42aa434r35,lp60d42aa434r36,lp60d42aa434r37,lp60d42aa434r38,lp60d42aa434r39,lp60d42aa434r40,lp60d42aa434r41],[14,6,1,2,2,5,-1,2,-2]⟩,⟨[lp60d42aa434r22,lp60d42aa434r34,lp60d42aa434r35,lp60d42aa434r36,lp60d42aa434r37,lp60d42aa434r38,lp60d42aa434r39,lp60d42aa434r40,lp60d42aa434r42],[14,6,1,2,2,5,-1,2,2]⟩,⟨[lp60d42aa434r22,lp60d42aa434r34,lp60d42aa434r35,lp60d42aa434r43,lp60d42aa434r44,lp60d42aa434r45,lp60d42aa434r46,lp60d42aa434r47,lp60d42aa434r48],[14,6,2,2,5,-1,2,1,-2]⟩,⟨[lp60d42aa434r22,lp60d42aa434r34,lp60d42aa434r35,lp60d42aa434r43,lp60d42aa434r44,lp60d42aa434r45,lp60d42aa434r46,lp60d42aa434r47,lp60d42aa434r49],[14,6,2,2,5,-1,2,1,-2]⟩,⟨[lp60d42aa434r22,lp60d42aa434r34,lp60d42aa434r35,lp60d42aa434r43,lp60d42aa434r44,lp60d42aa434r45,lp60d42aa434r46,lp60d42aa434r47,lp60d42aa434r50],[14,6,2,2,5,-1,2,1,2]⟩]
private theorem lp60d42aa434k6:FQ.allOk 8 lp60d42aa434c6=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c7:List FQ.C:=[⟨[lp60d42aa434r22,lp60d42aa434r23,lp60d42aa434r24,lp60d42aa434r25,lp60d42aa434r51,lp60d42aa434r52,lp60d42aa434r26,lp60d42aa434r53,lp60d42aa434r54,lp60d42aa434r28],[7,1,1,3,2,1,5,2,4,3]⟩,⟨[lp60d42aa434r7,lp60d42aa434r55,lp60d42aa434r56,lp60d42aa434r57,lp60d42aa434r58,lp60d42aa434r59,lp60d42aa434r60,lp60d42aa434r61,lp60d42aa434r62,lp60d42aa434r63],[22,2,-2,4,9,12,10,10,2,18]⟩]
private theorem lp60d42aa434k7:FQ.allOk 9 lp60d42aa434c7=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c8:List FQ.C:=[⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r69,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r72,lp60d42aa434r73,lp60d42aa434r74,lp60d42aa434r75,lp60d42aa434r76],[1,2095931998,11411754534,9686049111,720929710,203489416,360464905,313952038,1441859019,100,8965119702,313952038,-4062498078,1348834086]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r77,lp60d42aa434r35,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r79,lp60d42aa434r69,lp60d42aa434r71,lp60d42aa434r72,lp60d42aa434r75,lp60d42aa434r80],[1,2095931998,9872099777,60121076088,10406978821,203489416,1348834086,18116290070,674416943,11220933463,9058145135,-4155523411,19465123555]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r81,lp60d42aa434r79,lp60d42aa434r69,lp60d42aa434r72,lp60d42aa434r75,lp60d42aa434r82,lp60d42aa434r83],[2,4191863996,19186048358,20813957642,406978832,2697668172,9969894713,21688125458,1348833886,10844062929,12502910820,23511625816,23511625014]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r75,lp60d42aa434r85,lp60d42aa434r20,lp60d42aa434r86],[1,2095931998,9562917392,10406978821,203489416,1348833986,100,1755811408,406977321,10000001500,-7260168906,1755811408,2162789130,1081394465]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r75,lp60d42aa434r20,lp60d42aa434r87,lp60d42aa434r88],[1,2095931998,14830351616,10406978821,203489416,1348833986,100,2162788729,11755812908,-5504357498,2162789130,674416943,3511622816]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r75,lp60d42aa434r85,lp60d42aa434r89],[1,2095931998,10644311657,9686049111,720929710,203489416,1348833986,100,674416943,767442076,8918606835,-4736915021,674416943,720929910]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r75,lp60d42aa434r90,lp60d42aa434r91,lp60d42aa434r9],[1,2095931998,39562921892,406977321,10000001500,203489416,1348833986,100,674416943,10406978821,14902623424,19325586457,10000001700,18918608535]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r74,lp60d42aa434r75,lp60d42aa434r89,lp60d42aa434r92],[6,12575591988,19555455210,51597809596,10844063330,1220936496,8093003916,600,19001343729,21688124254,19001343729,-11338018328,40753748672,14954842071]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r93,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r75,lp60d42aa434r94,lp60d42aa434r89,lp60d42aa434r95],[4,8383727992,36179187099,16683970858,30783852355,10844062929,813957664,5395335944,400,14161758711,14491062845,5448728185,2697667772]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r93,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r73,lp60d42aa434r94,lp60d42aa434r95],[1,2095931998,5504357097,1992735083,4356515263,9058145135,1348833686,203489416,1348833986,100,4902621724,2806690126,674416943]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r74,lp60d42aa434r75,lp60d42aa434r89,lp60d42aa434r92],[2,4191863996,19372098222,1441859420,406978832,2697667972,200,6333781243,2883718038,6518485070,6333781243,-8124996156,11411754534,4984947357]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r93,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r75,lp60d42aa434r90,lp60d42aa434r96,lp60d42aa434r94,lp60d42aa434r92],[3,6287795994,13326386428,31220936463,4046501958,300,5075591769,204570043,16163809372,10753420760,19343138151,305234124,20132720063,3052340940]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r75,lp60d42aa434r90,lp60d42aa434r97,lp60d42aa434r94],[1,2095931998,12767875094,8372084861,2034893960,1348833986,100,674416943,4324148379,5574106902,3398303142,6447712617,101744708,2454948423]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r98,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r71,lp60d42aa434r73,lp60d42aa434r74,lp60d42aa434r99,lp60d42aa434r100],[1,2095931998,7807101484,10406978821,203489316,1348833986,100,100,674416943,2162793029,8244185692,674417043,2162794330,2752179149]⟩,⟨[lp60d42aa434r64,lp60d42aa434r65,lp60d42aa434r93,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r101,lp60d42aa434r69,lp60d42aa434r71,lp60d42aa434r102,lp60d42aa434r103],[1,2095931998,9593023778,5644309058,6488374585,3918604236,203489416,1348834086,200,674416943,813955043,2569770550,2451310862]⟩]
private theorem lp60d42aa434k8:FQ.allOk 13 lp60d42aa434c8=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c9:List FQ.C:=[⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r77,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r105,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r106,lp60d42aa434r69,lp60d42aa434r107,lp60d42aa434r99],[1,2095931998,2162791649,589389920,164652067,1403344963,7654800072,2752178749,203489416,1348834086,100,674416943,200,3499276661]⟩,⟨[lp60d42aa434r104,lp60d42aa434r35,lp60d42aa434r108,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r109,lp60d42aa434r69,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r111,lp60d42aa434r112,lp60d42aa434r113,lp60d42aa434r114,lp60d42aa434r115],[6,143331013540,9563,26209305670,1220936496,8093004516,400,4046501658,12575591988,48808180370,31093033522,18116283628,44325596855,-18116293591,27812516804]⟩,⟨[lp60d42aa434r104,lp60d42aa434r22,lp60d42aa434r108,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r79,lp60d42aa434r109,lp60d42aa434r69,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r111,lp60d42aa434r114,lp60d42aa434r116,lp60d42aa434r117],[1,11755815828,1725707942,10406978821,203489416,1348834086,26043813640,8681271280,674416943,2095931998,22909890642,2162791649,-10406979222,22162792130,2752178749]⟩,⟨[lp60d42aa434r104,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r79,lp60d42aa434r69,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r112,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r119,lp60d42aa434r27,lp60d42aa434r120],[8,66735883432,31093020238,24581383102,1627915328,21581343776,5395335544,16767455984,44348884812,13790713614,-13790713614,12715130089,10790672688,7279073270,31093046806]⟩,⟨[lp60d42aa434r104,lp60d42aa434r23,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r79,lp60d42aa434r70,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r111,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r121,lp60d42aa434r119,lp60d42aa434r122],[2,14830360376,31303682378,4340635640,406978832,5395335944,1348833886,4191863996,1494196624,4325583298,1348833886,5577038667,4340636040,2697668172,13481521050]⟩,⟨[lp60d42aa434r104,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r32,lp60d42aa434r70,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r111,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r76,lp60d42aa434r123,lp60d42aa434r124],[1,14830360376,4529070907,5877907914,203489416,200,674416943,2095931998,13851753866,2162791649,-5877910834,3125729165,1348834086,6552327777,7226747440]⟩,⟨[lp60d42aa434r104,lp60d42aa434r77,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r32,lp60d42aa434r70,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r76,lp60d42aa434r125],[1,2162791649,2205426869,3931131691,6713180166,3693798655,203489416,200,674416943,2095931998,747098312,674416943,941619906,1348834086,3693798855]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r126,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r79,lp60d42aa434r84,lp60d42aa434r69,lp60d42aa434r107,lp60d42aa434r112,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r120,lp60d42aa434r127],[4,8383727992,51228401942,5953486742,2697668174,813957664,10790671888,5395336344,2697667772,38930247910,19465123555,-19465123555,11154076733,5953500026,22162790125]⟩,⟨[lp60d42aa434r104,lp60d42aa434r35,lp60d42aa434r108,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r109,lp60d42aa434r69,lp60d42aa434r111,lp60d42aa434r112,lp60d42aa434r113,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r128,lp60d42aa434r129],[6,143331013540,9563,26209305670,1220936496,8093004516,400,4046501658,31093033522,18116283628,44325596855,-18116293591,27812516804,-48808180370,-12575591988]⟩,⟨[lp60d42aa434r104,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r114,lp60d42aa434r130,lp60d42aa434r87,lp60d42aa434r131,lp60d42aa434r132,lp60d42aa434r27],[2,16683970858,11220933463,9593024179,406978832,2697667972,200,4191863996,32453517888,-14130826746,14130826746,1348833886,4325583298,17040713387,8177333362]⟩,⟨[lp60d42aa434r104,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r118,lp60d42aa434r121,lp60d42aa434r87,lp60d42aa434r131,lp60d42aa434r122,lp60d42aa434r133],[2,19186048358,20813957642,406978832,2697667972,200,4191863996,4191864396,7065413373,1627915926,1348833886,4325583298,25139541742,21688125858]⟩,⟨[lp60d42aa434r104,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r111,lp60d42aa434r118,lp60d42aa434r87,lp60d42aa434r131,lp60d42aa434r134],[2,25614210934,9732560117,11081397525,406978832,2697667972,200,4191863996,4191864396,2976746692,5577040027,1348833886,1348836606,9732566759]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r77,lp60d42aa434r35,lp60d42aa434r23,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r135,lp60d42aa434r92,lp60d42aa434r136],[1,2095931998,10564690034,164652067,4088666681,11743466753,2752178749,203489416,1348833986,100,3499276661,3499276661,8401898385,2824859718,6998553122]⟩,⟨[lp60d42aa434r104,lp60d42aa434r77,lp60d42aa434r35,lp60d42aa434r23,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r137,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r95],[1,2162791649,6886170775,727907327,6702327722,4432558426,203489416,1348833986,100,1541862370,2095931998,5179656938,-1541862370,1680379677,2216279313]⟩,⟨[lp60d42aa434r104,lp60d42aa434r93,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r23,lp60d42aa434r67,lp60d42aa434r78,lp60d42aa434r98,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r110,lp60d42aa434r107,lp60d42aa434r114,lp60d42aa434r118,lp60d42aa434r138],[1,21831406225,372051563,27080382534,2098843456,12505822277,1348833986,203489416,100,674416943,2095931998,24537806770,-11220937286,8939685864,12098843645]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r77,lp60d42aa434r66,lp60d42aa434r79,lp60d42aa434r70,lp60d42aa434r111,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r140,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r142,lp60d42aa434r143],[7,14671523986,45754204634,72848851747,14244257720,4720918601,33226618014,28230636105,96534956476,14244257720,47753769483,137124398012,42681822489,267438211,1156987701]⟩]
private theorem lp60d42aa434k9:FQ.allOk 14 lp60d42aa434c9=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c10:List FQ.C:=[⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r66,lp60d42aa434r68,lp60d42aa434r98,lp60d42aa434r79,lp60d42aa434r69,lp60d42aa434r111,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r144,lp60d42aa434r142],[10,20959319980,104069788210,673254521,612287369,7493520700,6744169430,77455114489,51468149280,169866713708,44957982366,133860828296,30985514801,11103217149,749352270]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r93,lp60d42aa434r35,lp60d42aa434r126,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r69,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r145,lp60d42aa434r146,lp60d42aa434r147],[5,10479659990,86511665545,88035620716,142255935361,52034894105,6744169930,500,3372084715,142616351470,104342349105,285232701940,97325623790,4529072768,8040698456]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r108,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r69,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r145,lp60d42aa434r146,lp60d42aa434r148],[3,6287795994,15959239329,8040698456,31220936463,4046501958,300,2023250829,21244223234,14361218727,42488445868,32532188787,26232580450,305234124,19744205503]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r35,lp60d42aa434r126,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r69,lp60d42aa434r114,lp60d42aa434r149,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r150,lp60d42aa434r151,lp60d42aa434r120],[3,6287795994,23293406138,6488366187,31220936463,4046501958,300,2023250829,13104646594,9058145536,8256536247,26209292588,13104646594,610468248,32697668135]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r93,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r69,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r144,lp60d42aa434r152,lp60d42aa434r153],[3,6287795994,20058293707,31220936463,4046501958,300,2023250829,16168631465,53581486164,14361218727,42488445868,48805516320,8127933009,10168645053,305234124]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r130,lp60d42aa434r150,lp60d42aa434r154,lp60d42aa434r145],[9,18863387982,8389306981,93662809389,12139505874,900,6069752487,63732669702,43083656181,127465337604,77852360858,30191847855,19744205503,915702372,58953535847]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r130,lp60d42aa434r150,lp60d42aa434r154,lp60d42aa434r152],[9,18863387982,8389306981,93662809389,12139505874,900,6069752487,63732669702,43083656181,127465337604,77852360858,30191847855,78697741350,915702372,58953535847]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r77,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r111,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r130,lp60d42aa434r150,lp60d42aa434r155],[1,2095931998,15622114732,26347924358,10406978821,1348833986,100,674416943,23021409377,9794599958,6821967069,19589199716,6067841975,14170577910,203489416]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r130,lp60d42aa434r156,lp60d42aa434r145,lp60d42aa434r150],[9,18863387982,8389306981,93662809389,12139505874,900,6069752487,63732669702,43083656181,127465337604,77852360858,30191847855,915702372,58953535847,38058252943]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r156,lp60d42aa434r152,lp60d42aa434r3,lp60d42aa434r157],[9,18863387982,14883234835,12139505874,900,6069752487,54610576575,160744458492,43083656181,103046608884,116183784953,915702372,273171152,93662809389,36628093080]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r140,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r156,lp60d42aa434r152,lp60d42aa434r3,lp60d42aa434r158,lp60d42aa434r159],[6,12575591988,8093003916,600,4046501658,-2058180822,31623980780,53171812829,122379560276,96944153732,610468248,19670411198,62441872926,48898750750,7205252060]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r140,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r156,lp60d42aa434r152,lp60d42aa434r3,lp60d42aa434r160,lp60d42aa434r161],[27,56590163946,355101242456,36418517622,2700,53367940140,25896868980,39566913882,210061388088,356946813952,2747107116,9214972549,280988428167,35158682679,258501937086]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r22,lp60d42aa434r78,lp60d42aa434r98,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r114,lp60d42aa434r140,lp60d42aa434r136,lp60d42aa434r133,lp60d42aa434r152,lp60d42aa434r3,lp60d42aa434r162,lp60d42aa434r161],[27,56590163946,280624116200,36418517622,5494214232,2700,5751416796,11245631028,35904104394,166107674232,338022298264,45232599181,280988428167,12457840665,192571366302]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r77,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r70,lp60d42aa434r111,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r140,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r155],[1,2095931998,1451536822,6109504473,10406978821,1348833986,100,674416943,16953567402,4032948015,13790708068,2034893960,6821967069,19589199716,203489416]⟩,⟨[lp60d42aa434r104,lp60d42aa434r65,lp60d42aa434r126,lp60d42aa434r66,lp60d42aa434r78,lp60d42aa434r98,lp60d42aa434r69,lp60d42aa434r111,lp60d42aa434r114,lp60d42aa434r149,lp60d42aa434r141,lp60d42aa434r136,lp60d42aa434r163,lp60d42aa434r164,lp60d42aa434r28],[3,6287795994,9279180406,31220936463,4046502258,610468248,2023250829,7098843195,16360477250,26232580450,10698409239,32720953900,-88776156614,15750009002,600]⟩,⟨[lp60d42aa434r104,lp60d42aa434r77,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r109,lp60d42aa434r69,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r149,lp60d42aa434r128,lp60d42aa434r129],[3,8584306745,1768169860,17334095557,22964400216,8256536247,610468248,4046502258,200,2023250829,2095931798,6287795194,4210034789,-2095933398,-6287795994]⟩]
private theorem lp60d42aa434k10:FQ.allOk 14 lp60d42aa434c10=true:=by decide +kernel
@[reducible] private noncomputable def lp60d42aa434c11:List FQ.C:=[⟨[lp60d42aa434r104,lp60d42aa434r77,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r109,lp60d42aa434r69,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r149,lp60d42aa434r165,lp60d42aa434r166],[3,8584306745,1768169860,17334095557,22964400216,8256536247,610468248,4046502258,200,2023250829,2095931798,6287795194,4210034789,-1400,2095931998]⟩,⟨[lp60d42aa434r104,lp60d42aa434r77,lp60d42aa434r22,lp60d42aa434r35,lp60d42aa434r66,lp60d42aa434r67,lp60d42aa434r68,lp60d42aa434r78,lp60d42aa434r84,lp60d42aa434r69,lp60d42aa434r110,lp60d42aa434r139,lp60d42aa434r114,lp60d42aa434r149,lp60d42aa434r167],[1,2861435515,589390020,5778032319,7654800072,2752178749,203489416,1348833986,100,674416943,1397287532,698643866,2095931598,1403345063,698644466]⟩]
private theorem lp60d42aa434k11:FQ.allOk 14 lp60d42aa434c11=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofE3263x90p0r1:EvenRules53 32 ⟨20000003000,9593024179,-10844062929,5504357498,4902621724,-10406978821,-6251455410,674416943,2095931998,12569770470,203489416,200,200,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 0 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos yn ay ez ezr erz az d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.so h.pay.pos h.pay.pole.1 un yn ez ezr d0x0 d2x0
    ·rcases step53 r (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 2 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 3 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 4 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 ut ez erz d0x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 5 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez erz d0x0 d1x1 d5x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f5 lp60d42aa434k3 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 7 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut d0x0 d2x0 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f5 lp60d42aa434k3 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 7 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut erz d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f5 lp60d42aa434k3 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0)
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 10 ζ h.q.hc h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez erz az d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut erz d2x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 11 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut erz d2x0 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez erz d0x0 d1x1 d1x3 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 13 ζ h.q.hc h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 h.pay.floor ut ay ez erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 lp60d42aa434k8 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 uk yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.so h.pay.pos h.pay.pole.1 ur yn hg hw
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
  ·rcases step53 w (38) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 1 ζ h.q.hv.1 h.q.ha h.so h.pay.pos h.pay.pole.1 av yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 2 ζ h.q.hi h.q.ha h.bi h.pay.pos h.pay.pole.1 un av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f2 lp60d42aa434k1 0 d2x0 d3x0 d4x0)
      ·rcases step53 k (19) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exact False.elim (FQ.f6 lp60d42aa434k4 0 h.q.hv.1 h.b0 h.so ie d1x0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 3 ζ h.q.hv.1 h.bi h.so h.pay.pos un yn cm hg la high.eq d0x0 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 4 ζ h.b0 h.bi h.so h.pay.pos un ay cm hg ie high.eq d0x0 d1x0 d4x0 d5x0
     ·rcases step53 r (27) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 5 ζ h.q.hv.1 h.bi h.so h.pay.pos um ay cm hg ie high.eq d0x0 d2x0 d3x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos um ay cm hg high.eq d0x0 d2x0 d4x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact False.elim (FQ.f9 lp60d42aa434k7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0)
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 7 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pos un ut yn hg la high.eq d0x0 d4x0 d5x0
       ·exact False.elim (FQ.f5 lp60d42aa434k3 1 high.eq d1x0 d2x0 d3x0 d4x0 d5x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 8 ζ h.q.hv.1 h.q.ha h.so h.pay.pos h.pay.pole.1 av yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact False.elim (FQ.f8 lp60d42aa434k6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0)
     ·exact False.elim (FQ.f8 lp60d42aa434k6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0)
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact False.elim (FQ.f2 lp60d42aa434k1 1 ay d2x1 d3x0)
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 w (39) with d5x0|d5x0
       ·rcases step53 k (19) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 9 ζ h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut cm hg high.eq d2x1 d3x0 d4x0 d5x0 d6x0
        ·rcases h.vCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4,d7x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 10 ζ h.q.hi h.bi h.pay.pos h.pay.pole.1 ut cm hg d0x0 d1x0 d3x0 d4x0 d6x0 d7x0
         ·exact False.elim (FQ.f1 lp60d42aa434k0 0 d2x1 d7x1)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 11 ζ h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut cm hg ie d0x0 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases h.bucket hg with d6x0|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩|⟨d6x0,d6x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pos h.pay.pole.1 ut ay high.eq d4x0 d5x0 d6x0
        ·exact False.elim (FQ.f8 lp60d42aa434k6 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hw high.eq d0x0 d2x1 d6x0)
        ·exact False.elim (FQ.f8 lp60d42aa434k6 3 h.q.hv.1 h.q.hv.2 h.b0 h.so hw high.eq d0x0 d2x1 d6x0)
        ·exact False.elim (FQ.f8 lp60d42aa434k6 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hw high.eq d0x0 d2x1 d6x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 13 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pos h.pay.pole.1 ut ya cm hg high.eq d0x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 14 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 h.pay.floor ut ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·rcases h.cash67 with d4x0|⟨d4x0,d4x1⟩
      ·exact False.elim (FQ.f1 lp60d42aa434k0 1 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k9 15 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x1
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 0 ζ h.q.hc h.bi h.pay.pos h.pay.floor un yn ie lm high.eq d0x0 d1x0 d2x0 d3x0 d4x1
      ·rcases step53 p (53) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d4x1 d4x3 d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 2 ζ h.q.hc h.q.hi h.q.ha h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d4x1 d4x3 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut yn high.eq high.w2 d0x0 d1x0 d4x2 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 4 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn lm high.eq d0x0 d1x0 d2x0 d3x0 d4x1 d4x3
      ·exact False.elim (FQ.f7 lp60d42aa434k5 0 h.q.hv.1 ie lm high.eq d3x0 d4x1)
      ·exact False.elim (FQ.f7 lp60d42aa434k5 0 h.q.hv.1 ie lm high.eq d3x0 d4x1)
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact False.elim (FQ.f1 lp60d42aa434k0 2 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d3x3 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d3x3 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d3x1 d3x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie high.eq d0x0 d1x0 d3x1 d3x2 d4x3
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact False.elim (FQ.f1 lp60d42aa434k0 2 d3x0 d4x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x1 d4x2
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d6x0|d6x0
        ·rcases step53 k (27) with d7x0|d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 9 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay lm high.eq d0x0 d1x0 d2x0 d3x3 d4x1 d5x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 10 ζ h.q.hc h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d3x3 d4x1 d5x0 d7x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 11 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d1x0 d2x0 d3x3 d4x1 d5x0 d6x0 d7x0
        ·rcases step53 k (27) with d7x0|d7x0
         ·exact False.elim (FQ.f9 lp60d42aa434k7 1 h.q.he.2 ya high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d6x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 12 ζ h.q.hc h.q.hi h.pay.pole.1 h.pay.floor ut ay high.eq high.w5 d1x0 d2x0 d4x1 d5x0 d6x0 d7x0
       ·exact False.elim (FQ.f4 lp60d42aa434k2 0 h.q.he.2 h.bi d2x0 d4x1 d5x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d0x0 d1x0 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut ay ie lm high.eq high.w5 d0x0 d1x0 d4x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 14 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 h.pay.floor yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1 d2x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k10 15 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k11 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 av yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp60d42aa434k11 1 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofE3263x90p0r1
