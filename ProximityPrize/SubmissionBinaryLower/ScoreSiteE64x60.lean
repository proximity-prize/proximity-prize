import ProximityPrize.SubmissionBinaryLower.ScoreSiteE32x60
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3807284291 (.sub (.v 0) (.v 1))) (.mul 1098177978 (.v 1))) (.mul (-4153636319) (.v 2))) (.mul 1191136440 (.v 3))) (.mul 885681969 (.sub (.v 4) (.v 5)))) (.mul (-1718092431) (.v 6))) (.mul (-1189244869) (.sub (.v 7) (.v 5)))) (.mul 144473643 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 279588895 (.v 11))) (.mul 50000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr3:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr8:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr9:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr10:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr13:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr14:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr15:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr16:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr17:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr18:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr19:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr21:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr22:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr23:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr24:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fr25:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr26:FQ.R:=.le (.v 12) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr27:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def fr29:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 3807284291 (.sub (.v 0) (.v 1))) (.mul 1098177978 (.v 1))) (.mul (-4153636319) (.v 2))) (.mul 1191136440 (.v 3))) (.mul 885681969 (.sub (.v 4) (.v 5)))) (.mul (-1718092431) (.v 6))) (.mul (-1189244869) (.sub (.v 7) (.v 5)))) (.mul 144473643 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 279588895 (.v 11))) (.mul 50000000000 (.v 10))) (.mul 20342087 (.v 13))) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr31:FQ.R:=.le (.v 12) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr33:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr34:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr36:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr37:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr38:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr39:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr40:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 12))
private noncomputable def fr41:FQ.R:=.le (.sub (.v 13) (.v 12)) (.v 11)
private noncomputable def fr42:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr43:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 12))
private noncomputable def fr44:FQ.R:=.eq (.v 13) (.v 12)
private noncomputable def fr45:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr46:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr47:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr48:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr49:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr50:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr51:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr52:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr53:FQ.R:=.eq (.v 13) (.mul 3 (.v 12))
private noncomputable def fr54:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr55:FQ.R:=.le (.mul 4 (.v 12)) (.v 11)
private noncomputable def fr56:FQ.R:=.le (.mul 8 (.v 12)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr57:FQ.R:=.eq (.v 13) (.mul 2 (.v 12))
private noncomputable def fr58:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 23297190208 (.sub (.v 0) (.v 1))) (.mul 18028088836 (.v 1))) (.mul (-19363625779) (.v 2))) (.mul 9355582271 (.v 3))) (.mul 6766611652 (.sub (.v 4) (.v 5)))) (.mul (-2330668691) (.v 6))) (.mul (-9193523801) (.sub (.v 7) (.v 5)))) (.mul (-712727192) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2248605700 (.v 11))) (.mul 50000000000 (.v 10))) (.k 0)
private noncomputable def fr59:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr60:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr61:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr62:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr63:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 23297190208 (.sub (.v 0) (.v 1))) (.mul 18028088836 (.v 1))) (.mul (-19363625779) (.v 2))) (.mul 9355582271 (.v 3))) (.mul 6766611652 (.sub (.v 4) (.v 5)))) (.mul (-2330668691) (.v 6))) (.mul (-9193523801) (.sub (.v 7) (.v 5)))) (.mul (-712727192) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2248605700 (.v 11))) (.mul 118732911 (.v 6))) (.mul 50000000000 (.v 10))) (.mul 10832220 (.v 13))) (.k 0)
private noncomputable def fr64:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr66:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr67:FQ.R:=.le (.k 1) (.v 6)
private noncomputable def fr68:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr69:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 206833299 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 98924652 (.v 3))) (.mul 108757251 (.sub (.v 4) (.v 5)))) (.mul (-163301451) (.v 6))) (.mul (-23695308) (.sub (.v 7) (.v 5)))) (.mul 60918365 (.v 9))) (.mul 5000000000 (.v 8))) (.mul 29205283 (.v 10))) (.mul 5060949 (.v 11))) (.mul 4867544 (.v 12))) (.k 0)
private noncomputable def fr70:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr71:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr72:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr73:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr74:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr75:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 206833299 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 98924652 (.v 3))) (.mul 108757251 (.sub (.v 4) (.v 5)))) (.mul (-163301451) (.v 6))) (.mul (-23695308) (.sub (.v 7) (.v 5)))) (.mul 60918365 (.v 9))) (.mul 5000000000 (.v 8))) (.mul 29205283 (.v 11))) (.mul 5060949 (.v 12))) (.mul 4867544 (.v 13))) (.k 0)
private noncomputable def fr76:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def fr77:FQ.R:=.le (.v 10) (.v 11)
private noncomputable def fr78:FQ.R:=.le (.mul (-6) (.v 10)) (.v 13)
private noncomputable def fr79:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr80:FQ.R:=.le (.neg (.v 10)) (.v 12)
private noncomputable def fr81:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 10)
private noncomputable def fr82:FQ.R:=.le (.mul (-4) (.v 10)) (.v 13)
private noncomputable def fr83:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr84:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 206833299 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 98924652 (.v 3))) (.mul 108757251 (.sub (.v 4) (.v 5)))) (.mul (-163301451) (.v 6))) (.mul (-23695308) (.sub (.v 7) (.v 5)))) (.mul 60918365 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 29205283 (.v 13))) (.mul 5060949 (.v 14))) (.mul 4867544 (.v 15))) (.k 0)
private noncomputable def fr85:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fr86:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr87:FQ.R:=.le (.neg (.v 12)) (.v 14)
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.v 12)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr89:FQ.R:=.le (.mul (-6) (.v 12)) (.v 15)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.v 5)) (.v 8)
private noncomputable def fr91:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 10))
private noncomputable def fr92:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 10))
private noncomputable def fr93:FQ.R:=.le (.add (.mul (-6) (.v 10)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr94:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 206833299 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 98924652 (.v 3))) (.mul 108757251 (.sub (.v 4) (.v 5)))) (.mul (-163301451) (.v 6))) (.mul (-23695308) (.sub (.v 7) (.v 5)))) (.mul 60918365 (.v 9))) (.mul 5000000000 (.v 8))) (.mul (-93111690) (.v 11))) (.mul 29205283 (.v 12))) (.mul 5060949 (.v 13))) (.mul 4867544 (.v 14))) (.k 0)
private noncomputable def fr95:FQ.R:=.le (.neg (.v 10)) (.v 13)
private noncomputable def fr96:FQ.R:=.le (.add (.v 10) (.v 6)) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.add (.mul (-6) (.v 10)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr98:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr99:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 206833299 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 98924652 (.v 3))) (.mul 108757251 (.sub (.v 4) (.v 5)))) (.mul (-163301451) (.v 6))) (.mul (-23695308) (.sub (.v 7) (.v 5)))) (.mul 60918365 (.v 10))) (.mul 5000000000 (.v 9))) (.mul (-93111690) (.v 12))) (.mul 29205283 (.v 13))) (.mul 5060949 (.v 14))) (.mul 4867544 (.v 15))) (.k 0)
private noncomputable def fr100:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 12) (.v 11)) (.v 10)
private noncomputable def fr102:FQ.R:=.le (.neg (.v 11)) (.v 14)
private noncomputable def fr103:FQ.R:=.le (.add (.v 11) (.v 6)) (.v 4)
private noncomputable def fr104:FQ.R:=.le (.add (.mul (-6) (.v 11)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr105:FQ.R:=.le (.add (.mul 2 (.v 12)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr106:FQ.R:=.le (.sub (.v 11) (.v 10)) (.v 9)
private noncomputable def fr107:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr108:FQ.R:=.le (.mul (-6) (.v 10)) (.v 14)
private noncomputable def fr109:FQ.R:=.le (.mul (-6) (.v 11)) (.v 15)
private noncomputable def fr110:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 10))
private noncomputable def fr112:FQ.R:=.le (.mul 3 (.v 10)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr113:FQ.R:=.le (.v 11) (.v 12)
private noncomputable def fr114:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr115:FQ.R:=.le (.sub (.v 16) (.v 11)) (.v 14)
private noncomputable def fr116:FQ.R:=.le (.v 16) (.v 11)
private noncomputable def fr117:FQ.R:=.le (.mul (-2) (.v 11)) (.v 15)
private noncomputable def fr118:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr119:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr120:FQ.R:=.le (.sub (.v 15) (.v 10)) (.v 13)
private noncomputable def fr121:FQ.R:=.le (.v 15) (.v 10)
private noncomputable def fr122:FQ.R:=.le (.mul (-2) (.v 10)) (.v 14)
private noncomputable def fr123:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr124:FQ.R:=.le (.v 16) (.mul 2 (.v 11))
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.v 11)) (.v 14)
private noncomputable def fr126:FQ.R:=.le (.mul 0 (.v 11)) (.v 15)
private noncomputable def fr127:FQ.R:=.le (.v 15) (.mul 2 (.v 10))
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.v 10)) (.v 13)
private noncomputable def fr129:FQ.R:=.le (.mul 0 (.v 10)) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr131:FQ.R:=.le (.v 16) (.mul 3 (.v 11))
private noncomputable def fr132:FQ.R:=.le (.mul 7 (.v 11)) (.v 15)
private noncomputable def fr133:FQ.R:=.le (.v 15) (.mul 3 (.v 10))
private noncomputable def fr134:FQ.R:=.le (.mul 7 (.v 10)) (.v 14)
private noncomputable def fr135:FQ.R:=.le (.mul 4 (.v 10)) (.v 13)
private noncomputable def fr136:FQ.R:=.le (.mul 15 (.v 10)) (.v 14)
private noncomputable def fr137:FQ.R:=.eq (.v 11) (.v 10)
private noncomputable def fr138:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr139:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr140:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr141:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr142:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr143:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr144:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr145:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr146:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.v 11)) (.v 12)
private noncomputable def fr148:FQ.R:=.le (.add (.mul (-4) (.v 11)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr149:FQ.R:=.le (.mul 2 (.v 10)) (.v 11)
private noncomputable def fr150:FQ.R:=.le (.add (.mul (-4) (.v 10)) (.mul 2 (.v 15))) (.v 14)
private noncomputable def fr151:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 11)) (.v 10))
private noncomputable def fr152:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.v 0)) (.v 1)
private noncomputable def fr154:FQ.R:=.eq (.v 1) (.v 0)
private noncomputable def fr155:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr156:FQ.R:=.le (.mul 4 (.v 11)) (.v 15)
private noncomputable def fr157:FQ.R:=.eq (.v 9) (.v 11)
private noncomputable def fr158:FQ.R:=.eq (.v 11) (.mul 3 (.v 10))
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 9))
private noncomputable def fr160:FQ.R:=.le (.mul 4 (.v 10)) (.v 9)
private noncomputable def fr161:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr162:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr163:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 11))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 11))
private noncomputable def fr165:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 11))
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 11))
private noncomputable def fr167:FQ.R:=.le (.mul 3 (.v 11)) (.v 15)
private noncomputable def fr168:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr170:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr171:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 11))
private noncomputable def fr172:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr174:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 206833299 (.sub (.v 0) (.v 1))) (.mul 109817879 (.v 1))) (.mul (-415363707) (.v 2))) (.mul 98924652 (.v 3))) (.mul 108757251 (.sub (.v 4) (.v 5)))) (.mul (-163301451) (.v 6))) (.mul (-23695308) (.sub (.v 7) (.v 5)))) (.mul 60918365 (.v 11))) (.mul 5000000000 (.v 10))) (.mul (-93111690) (.v 13))) (.mul 29205283 (.v 14))) (.mul 5060949 (.v 15))) (.mul 4867544 (.v 16))) (.k 0)
private noncomputable def fr175:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr176:FQ.R:=.le (.neg (.v 12)) (.v 15)
private noncomputable def fr177:FQ.R:=.le (.mul (-2) (.v 12)) (.v 16)
private noncomputable def fr178:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 12))
private noncomputable def fr179:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr180:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def fr181:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr182:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def fr183:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 5))
private noncomputable def fr185:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr186:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr187:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr188:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr190:FQ.R:=.eq (.v 12) (.v 11)
private noncomputable def fr191:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr192:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 11))
private noncomputable def fr193:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr194:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr195:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 10))
private noncomputable def fr196:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr197:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr198:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def fr199:FQ.R:=.le (.mul (-6) (.v 12)) (.v 16)
private noncomputable def fr200:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr201:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr202:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr203:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr205:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr206:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr207:FQ.R:=.eq (.v 7) (.v 6)
private noncomputable def fr208:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr209:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr210:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 11))
private noncomputable def fr212:FQ.R:=.le (.mul 8 (.v 11)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr213:FQ.R:=.eq (.v 10) (.v 12)
private noncomputable def fr214:FQ.R:=.le (.mul (-4) (.v 11)) (.v 15)
private noncomputable def fr215:FQ.R:=.eq (.v 12) (.mul 3 (.v 11))
private noncomputable def fr216:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 10))
private noncomputable def fr217:FQ.R:=.le (.mul 4 (.v 11)) (.v 10)
private noncomputable def fr218:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1464960135 (.sub (.v 0) (.v 1))) (.mul 1261061203 (.v 1))) (.mul (-1478220514) (.v 2))) (.mul 513947569 (.v 3))) (.mul 716821815 (.sub (.v 4) (.v 5)))) (.mul (-483655891) (.v 6))) (.mul (-203898931) (.sub (.v 7) (.v 5)))) (.mul (-101437123) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 304706594 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 146259185 (.v 12))) (.mul 30980778 (.v 13))) (.mul 24376528 (.v 14))) (.k 0)
private noncomputable def fr219:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1464960135 (.sub (.v 0) (.v 1))) (.mul 1261061203 (.v 1))) (.mul (-1478220514) (.v 2))) (.mul 513947569 (.v 3))) (.mul 716821815 (.sub (.v 4) (.v 5)))) (.mul (-483655891) (.v 6))) (.mul (-203898931) (.sub (.v 7) (.v 5)))) (.mul (-101437123) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 304706594 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 146259185 (.v 13))) (.mul 30980778 (.v 14))) (.mul 24376528 (.v 15))) (.k 0)
private noncomputable def fr220:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 12)
private noncomputable def fr222:FQ.R:=.le (.mul (-4) (.v 12)) (.v 15)
private noncomputable def fr223:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def fr225:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr226:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr227:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.v 12))
private noncomputable def fr228:FQ.R:=.le (.add (.mul (-6) (.v 12)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr229:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1464960135 (.sub (.v 0) (.v 1))) (.mul 1261061203 (.v 1))) (.mul (-1478220514) (.v 2))) (.mul 513947569 (.v 3))) (.mul 716821815 (.sub (.v 4) (.v 5)))) (.mul (-483655891) (.v 6))) (.mul (-203898931) (.sub (.v 7) (.v 5)))) (.mul (-101437123) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 304706594 (.v 11))) (.mul 5000000000 (.v 10))) (.mul (-489571002) (.v 13))) (.mul 146259185 (.v 14))) (.mul 30980778 (.v 15))) (.mul 24376528 (.v 16))) (.k 0)
private noncomputable def fr230:FQ.R:=.le (.add (.v 12) (.v 6)) (.v 4)
private noncomputable def fr231:FQ.R:=.le (.add (.mul (-6) (.v 12)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr232:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr233:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr234:FQ.R:=.le (.add (.mul 2 (.v 13)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr235:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 12)
private noncomputable def fr236:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 12))
private noncomputable def fr237:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr238:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr239:FQ.R:=.le (.mul 3 (.v 12)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr240:FQ.R:=.le (.sub (.v 17) (.v 12)) (.v 15)
private noncomputable def fr241:FQ.R:=.le (.v 17) (.v 12)
private noncomputable def fr242:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 13))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr243:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr244:FQ.R:=.le (.v 17) (.mul 2 (.v 12))
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.v 12)) (.v 15)
private noncomputable def fr246:FQ.R:=.le (.mul 0 (.v 12)) (.v 16)
private noncomputable def fr247:FQ.R:=.le (.v 17) (.mul 3 (.v 12))
private noncomputable def fr248:FQ.R:=.le (.mul 7 (.v 12)) (.v 16)
private noncomputable def fr249:FQ.R:=.le (.mul 4 (.v 12)) (.v 15)
private noncomputable def fr250:FQ.R:=.le (.mul 15 (.v 12)) (.v 16)
private noncomputable def fr251:FQ.R:=.le (.mul 2 (.v 12)) (.v 13)
private noncomputable def fr252:FQ.R:=.le (.add (.mul (-4) (.v 12)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr253:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 13)) (.v 12))
private noncomputable def fr254:FQ.R:=.le (.mul 4 (.v 13)) (.v 15)
private noncomputable def fr255:FQ.R:=.le (.mul 4 (.v 13)) (.v 17)
private noncomputable def fr256:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 12))
private noncomputable def fr257:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 12))
private noncomputable def fr258:FQ.R:=.le (.mul 3 (.v 12)) (.v 16)
private noncomputable def fr259:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 12))
private noncomputable def fr260:FQ.R:=.le (.mul (-4) (.v 12)) (.v 16)
private noncomputable def fr261:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 483223508 (.sub (.v 0) (.v 1))) (.mul 166051726 (.v 1))) (.mul (-462289094) (.v 2))) (.mul 139969942 (.v 3))) (.mul 103175996 (.sub (.v 4) (.v 5)))) (.mul (-108719589) (.v 6))) (.mul (-138795598) (.sub (.v 7) (.v 5)))) (.mul 19867225 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 33361410 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr262:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 483223508 (.sub (.v 0) (.v 1))) (.mul 166051726 (.v 1))) (.mul (-462289094) (.v 2))) (.mul 139969942 (.v 3))) (.mul 103175996 (.sub (.v 4) (.v 5)))) (.mul (-108719589) (.v 6))) (.mul (-138795598) (.sub (.v 7) (.v 5)))) (.mul 19867225 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 33361410 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 767165 (.v 13))) (.k 0)
private noncomputable def fr263:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) (-1))
private noncomputable def fr264:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr265:FQ.R:=.le (.mulr (.v 12) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr266:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 0)
private noncomputable def fr267:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mulr (.v 4) 0)
private noncomputable def fr268:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr269:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr270:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr271:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 7)
private noncomputable def fr272:FQ.R:=.le (.mulr (.v 12) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr273:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 2)
private noncomputable def fr274:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr275:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr276:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 1)
private noncomputable def fr277:FQ.R:=.le (.mulr (.v 12) 2) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr278:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 483223508 (.sub (.v 0) (.v 1))) (.mul 166051726 (.v 1))) (.mul (-462289094) (.v 2))) (.mul 139969942 (.v 3))) (.mul 103175996 (.sub (.v 4) (.v 5)))) (.mul (-108719589) (.v 6))) (.mul (-138795598) (.sub (.v 7) (.v 5)))) (.mul 19867225 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 33361410 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 767165 (.v 12))) (.k 0)
private noncomputable def fr279:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr280:FQ.R:=.le (.mulr (.v 12) 3) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr281:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 2))
private noncomputable def fr282:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 63))
private noncomputable def fr284:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr285:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr286:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr287:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 8)
private noncomputable def fr288:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr289:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 7)
private noncomputable def fr290:FQ.R:=.le (.mulr (.v 12) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr291:FQ.R:=.le (.mulr (.v 12) 9) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr292:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1005517523 (.sub (.v 0) (.v 1))) (.mul 676406247 (.v 1))) (.mul (-717060416) (.v 2))) (.mul 356120739 (.v 3))) (.mul 240905212 (.sub (.v 4) (.v 5)))) (.mul (-95763555) (.v 6))) (.mul (-339661358) (.sub (.v 7) (.v 5)))) (.mul (-22444583) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 82296805 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr293:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1005517523 (.sub (.v 0) (.v 1))) (.mul 676406247 (.v 1))) (.mul (-717060416) (.v 2))) (.mul 356120739 (.v 3))) (.mul 240905212 (.sub (.v 4) (.v 5)))) (.mul (-95763555) (.v 6))) (.mul (-339661358) (.sub (.v 7) (.v 5)))) (.mul (-22444583) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 82296805 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 20 (.v 13))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr140,fr141,fr142],[1,1,1]⟩,⟨[fr143,fr144,fr145],[1,1,1]⟩,⟨[fr152,fr153,fr154],[(-1),1,1]⟩,⟨[fr140,fr142,fr141],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr181,fr267,fr268,fr187,fr269],[2,1,3,1,2]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr180,fr181,fr182,fr183,fr184,fr185,fr186,fr187],[(-7),10,12,(-6),1,10,(-6),2]⟩]
private theorem frk2:FQ.allOk 7 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr202,fr203,fr204,fr205,fr206,fr207,fr208,fr209,fr210],[(-2),1,3,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk3:FQ.allOk 8 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[1,2160017324,978640431,549088989,50288947286,14615614,144473643,279588895,(-92958462),1957280363,739452000,733114342]⟩,⟨[fr0,fr12,fr3,fr4,fr5,fr6,fr7,fr13,fr8,fr10,fr14,fr15],[1,11002823581,2709106313,50288947286,14615614,144473643,279588895,4320034648,4227076186,739452000,5746937630,3341394217]⟩,⟨[fr0,fr1,fr3,fr4,fr5,fr16,fr7,fr13,fr17,fr18,fr9,fr10,fr19],[1,2113538093,595568220,50288947286,14615614,144473643,279588895,686635111,304729363,144473643,475269602,145775351,580952606]⟩,⟨[fr0,fr1,fr12,fr3,fr4,fr5,fr16,fr7,fr13,fr17,fr18,fr8,fr20],[1,2694490699,1267588216,14615614,50288947286,14615614,144473643,279588895,1267587717,2047587181,144473643,(-1161905212),1597082467]⟩,⟨[fr0,fr1,fr3,fr4,fr5,fr6,fr7,fr13,fr17,fr21,fr22,fr23],[3,6391926764,1735392175,150866841858,43846842,433420929,838766685,1957280363,1781029947,51312485,1415966983,876015960]⟩,⟨[fr58,fr59,fr1,fr60,fr3,fr4,fr5,fr6,fr7,fr17,fr8,fr61],[48,49949187158,76489405092,41533768666,176427460764,2331578189568,184913593584,16523817923,107933073600,111872097168,69922047184,50734723139]⟩,⟨[fr261,fr1,fr2,fr3,fr4,fr6,fr7,fr72,fr17,fr9,fr10,fr11],[1,247186811,75036788,69984971,5039734450,19867225,33361410,2057424,26081784,126070794,5543593,42728843]⟩,⟨[fr261,fr1,fr12,fr3,fr4,fr175,fr6,fr7,fr13,fr8,fr10,fr14],[1,195598813,101096994,121572969,5037677026,2057424,19867225,33361410,77094212,103175996,31625377,85953367]⟩,⟨[fr261,fr1,fr12,fr3,fr4,fr175,fr6,fr7,fr13,fr17,fr8,fr20],[1,281552180,101096994,35619602,5037677026,2057424,19867225,33361410,77094212,171906734,(-68730738),140281357]⟩,⟨[fr261,fr1,fr30,fr3,fr4,fr6,fr7,fr13,fr72,fr17,fr21,fr23],[2,495078867,8344120,139264697,10079468900,39734450,66722820,75703076,4114848,137621254,705245,64615890]⟩,⟨[fr292,fr59,fr1,fr60,fr3,fr4,fr5,fr6,fr7,fr17,fr8,fr61],[24,1081652854,4745470788,823474250,3153199836,118922660016,3447487488,264593299,1975123320,2298325320,1053398936,803263291]⟩]
private theorem frk4:FQ.allOk 12 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr0,fr24,fr1,fr25,fr2,fr3,fr4,fr5,fr6,fr7,fr13,fr17,fr26],[6,43150381,13469579902,1490401926,963680576,2785057976,301733683716,87693684,866841858,1677533370,4908162010,4436712000,43150381]⟩,⟨[fr0,fr24,fr1,fr27,fr2,fr3,fr4,fr5,fr6,fr7,fr13,fr17,fr28],[3,102624970,6237989309,745200963,978640930,1889329630,150866841858,43846842,433420929,838766685,1957280363,1473155037,102624970]⟩,⟨[fr58,fr24,fr1,fr60,fr3,fr4,fr5,fr6,fr7,fr17,fr18,fr62,fr26,fr61],[32,9992109044,50992936728,11039450058,117618307176,1554385459712,123275729056,2691014089,71955382400,74581398112,49949187158,49949187158,9992109044,25498284233]⟩,⟨[fr58,fr24,fr59,fr1,fr60,fr3,fr4,fr5,fr6,fr7,fr17,fr28,fr61],[48,34961023592,49949187158,76489405092,41533768666,176427460764,2331578189568,184913593584,16523817923,107933073600,111872097168,34961023592,50734723139]⟩,⟨[fr69,fr1,fr2,fr3,fr70,fr5,fr71,fr4,fr72,fr17,fr73,fr8,fr7,fr74],[2,168426678,99,25604162,10000000000,221332012,121836730,58410566,195727949,130874854,37552580,(-109088400),10121898,9735088]⟩,⟨[fr261,fr85,fr1,fr30,fr2,fr3,fr4,fr175,fr6,fr16,fr7,fr17,fr18,fr26],[8,(-22174372),1999668860,364005116,278013686,537705396,40301416208,16459392,146305247,12632553,266891280,591743026,12632553,22174372]⟩,⟨[fr261,fr85,fr1,fr30,fr2,fr3,fr4,fr6,fr7,fr13,fr72,fr17,fr28],[1,(-705245),246481566,35069515,33013190,70690216,5039734450,19867225,33361410,6954083,2057424,66694892,705245]⟩,⟨[fr278,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr7,fr49,fr191,fr39,fr275,fr279],[20,4546391720,854576860,1348056528,1002354920,100794689000,82296960,397344500,123623544,677527595,139736989,397344500,149516774,(-543604656)]⟩,⟨[fr278,fr1,fr3,fr4,fr175,fr6,fr16,fr66,fr161,fr49,fr188,fr284,fr285,fr10],[14,3460615354,979789594,70527478364,28803936,273288172,4852978,593350824,473464249,489884529,156203757,155686580,936593,1958284720]⟩,⟨[fr278,fr1,fr27,fr3,fr4,fr175,fr46,fr161,fr188,fr284,fr285,fr9,fr179,fr138],[4,988747244,319997609,279939884,20150708104,8229696,68596939,275242508,114613149,44481880,267598,729396840,148065839,239512311]⟩,⟨[fr292,fr85,fr59,fr1,fr60,fr3,fr4,fr5,fr7,fr17,fr18,fr62,fr26,fr61],[4,(-88612288),3879943,790911798,49047942,525533306,19820443336,574581248,329187220,383054220,264593299,264593299,88612288,89778332]⟩,⟨[fr292,fr85,fr59,fr1,fr60,fr3,fr4,fr5,fr6,fr7,fr17,fr28,fr61],[24,(-526699468),1081652854,4745470788,823474250,3153199836,118922660016,3447487488,264593299,1975123320,2298325320,526699468,803263291]⟩]
private theorem frk5:FQ.allOk 13 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr29,fr24,fr1,fr30,fr27,fr2,fr3,fr4,fr5,fr6,fr7,fr31,fr32,fr9],[1,20342087,2113538093,686635111,1426087111,292005320,595568220,50288947286,14615614,144473643,279588895,20342087,593676649,1084728328]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr2,fr3,fr4,fr5,fr6,fr7,fr31,fr33,fr21],[6,122052522,11002823581,3914560726,4994462772,5314091814,5251814297,301733683716,87693684,866841858,1677533370,122052522,7124119788,1883654917]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr4,fr5,fr34,fr6,fr7,fr31,fr32,fr35,fr15],[1,20342087,2709106313,91066891,2021655331,50288947286,4077185042,4062569428,144473643,279588895,20342087,1189244869,1191136440,303562900]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr6,fr7,fr31,fr32,fr19,fr36],[5,101710435,9482962137,4517903883,6045707227,4062569428,251444736430,73078070,722368215,1397944475,101710435,1883654917,2544754928,2169456656]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr34,fr6,fr7,fr31,fr32,fr37],[1,20342087,2405543413,394629791,1718092431,303562900,50288947286,2559370542,2544754928,144473643,279588895,20342087,885681969,584010640]⟩,⟨[fr29,fr24,fr1,fr12,fr30,fr27,fr3,fr4,fr5,fr16,fr7,fr31,fr38,fr39,fr40],[5,82378417,6896271023,484126823,3423509546,6398401331,2265138894,251444736430,73078070,722368215,1397944475,3041095653,(-1469692609),2192060824,739679309]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr4,fr5,fr16,fr41,fr38,fr42,fr43,fr44,fr9,fr45],[3,53251823,8127318939,3391265643,2925677434,150866841858,43846842,455344350,838766685,7141143927,2228599859,(-893352330),4468095472,9069643314,21923421]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr4,fr5,fr46,fr41,fr47,fr42,fr43,fr44,fr9,fr48],[30,532518230,81273189390,41053800357,22115630413,1508668418580,438468420,2587700427,8387666850,14282287854,862566809,(-8933523300),44680954720,83555289213,6921909717]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr4,fr5,fr16,fr41,fr38,fr49,fr43,fr44,fr50,fr51],[3,53251823,8127318939,1162665784,5154277293,150866841858,43846842,433420929,838766685,2683944209,4457199718,(-893352330),4468095472,(-6530555699),2250523280]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr16,fr31,fr49,fr47,fr42,fr39,fr52],[102,10079309792,195725244816,75156110406,140013633022,40892317770,5129472623172,1490792628,14736311586,10079309792,26380740093,6834855621,1706443028,19855640670,(-28518067290)]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr16,fr49,fr42,fr39,fr43,fr53,fr54],[84,69764913222,137062475892,58676864748,112625009304,36892429044,4224271572024,1227711576,12135786012,8859704790,4889742222,26805012678,6834855621,(-36924682316),7828489060]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr16,fr41,fr49,fr47,fr42,fr39,fr55],[102,21878481670,195725244816,75156110406,140013633022,40892317770,5129472623172,1490792628,14736311586,18438757498,26380740093,6834855621,1706443028,19855640670,10079309792]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr16,fr41,fr38,fr49,fr47,fr56,fr44],[26,3354127650,60992642736,20136850486,37758029982,9444121402,1307512629436,380005964,3756314718,7269311270,3756314718,12520302050,3456186612,3020326159,13539170352]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr16,fr49,fr47,fr42,fr39,fr57,fr52],[102,20158619584,195725244816,75156110406,140013633022,40892317770,5129472623172,1490792628,14736311586,26380740093,6834855621,1706443028,19855640670,(-10079309792),(-28518067290)]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr3,fr4,fr5,fr16,fr38,fr42,fr39,fr53,fr54,fr9],[3,50584179,5469185370,2497913313,3543169075,915275751,150866841858,43846842,433420929,1781029947,739679309,871428909,(-16861393),279588895,2816177004]⟩,⟨[fr29,fr24,fr1,fr30,fr27,fr4,fr5,fr16,fr49,fr47,fr39,fr53,fr54,fr51,fr21],[18,303505074,29029900742,10652988970,19248629338,905201051148,263081052,2600525574,6161109747,905013987,9867006446,(-101168358),1677533370,7266480872,853221514]⟩,⟨[fr63,fr24,fr59,fr1,fr27,fr3,fr4,fr5,fr64,fr7,fr31,fr32,fr61,fr9],[2,21664440,3811789826,1182620473,2773022355,9355582271,97149091232,9355582271,1650849205,4497211400,21664440,9031465331,1425454384,1304922474]⟩,⟨[fr63,fr24,fr59,fr1,fr3,fr4,fr5,fr64,fr46,fr7,fr31,fr32,fr61,fr33,fr51],[8,86657760,12637314356,3425559418,38727251558,388596364928,48514418504,17695486240,4893583473,17988845600,86657760,34820938850,808234063,2609844948,4893583473]⟩,⟨[fr63,fr24,fr59,fr1,fr27,fr3,fr4,fr5,fr34,fr7,fr31,fr32,fr61,fr35],[1,10832220,3556744118,1416734839,2211935780,3852366533,48574545616,7806526180,3954159647,2248605700,10832220,5341157268,712727192,1650849205]⟩,⟨[fr63,fr24,fr59,fr65,fr12,fr27,fr3,fr4,fr5,fr46,fr7,fr31,fr38,fr39,fr40],[4,20969372,3813853912,12824421440,33493656868,2683956188,21573253064,194298182464,15409466132,2850908768,8994422800,18072720280,(-9014695700),6163786932,4512937727]⟩,⟨[fr63,fr24,fr59,fr1,fr4,fr5,fr46,fr41,fr66,fr38,fr47,fr42,fr43,fr44,fr9],[12,722321750,51108636692,63229216464,582894547392,46228398396,8552726304,26983268400,65913569828,(-8552719116),46228398396,2396,(-28066746813),140694890728,166449939520]⟩,⟨[fr63,fr24,fr59,fr1,fr4,fr5,fr46,fr41,fr38,fr49,fr47,fr43,fr44,fr51,fr67],[36,2166965250,71766952870,189687649392,1748683642176,138685195188,25658178912,80949805200,90523573366,174272632011,80594322643,(-84200240439),422084672184,116181752278,81558957206]⟩,⟨[fr63,fr24,fr59,fr68,fr60,fr3,fr4,fr5,fr46,fr49,fr47,fr42,fr39,fr57,fr52],[444,637570511672,1182564043164,285688417222,21012737490,1730346569196,21567098253504,1710450740652,316450873248,114448672287,378107326239,207006031078,304567219986,(-318785255836),(-998380930800)]⟩,⟨[fr63,fr24,fr59,fr60,fr3,fr4,fr5,fr46,fr49,fr47,fr42,fr39,fr43,fr53,fr54],[1632,3296954061906,4393049739828,494186671044,6406520646324,79273658445312,6287062181856,1163170777344,397512275118,880193535996,753165724578,1096326396390,428532625833,(-1956049938968),1223241500800]⟩,⟨[fr63,fr24,fr59,fr68,fr60,fr3,fr4,fr5,fr46,fr41,fr49,fr47,fr42,fr39,fr55],[444,595545348380,1182564043164,285688417222,21012737490,1730346569196,21567098253504,1710450740652,316450873248,679595674964,114448672287,378107326239,207006031078,304567219986,318785255836]⟩,⟨[fr63,fr24,fr59,fr1,fr3,fr4,fr5,fr34,fr46,fr41,fr66,fr47,fr42,fr56,fr44],[6,25577001316,24841591753,29476428453,2138179779,291447273696,100637356214,77523157016,4276363152,13491634200,30105878542,20976019419,1425454384,12964283517,64645632620]⟩,⟨[fr63,fr24,fr59,fr1,fr3,fr4,fr5,fr46,fr38,fr49,fr42,fr39,fr53,fr54,fr9],[6,4212,18431508160,1315089334,25833974728,291447273696,23114199198,4276363152,26607392548,487003445,11038842595,2232772085,(-1404),4497211400,1966753642]⟩,⟨[fr63,fr24,fr59,fr1,fr3,fr4,fr5,fr46,fr49,fr47,fr42,fr39,fr53,fr54,fr21],[36,25272,157903573130,31547798089,131346586283,1748683642176,138685195188,25658178912,29529413218,26607392548,13018270474,13396632510,(-8424),26983268400,23657262085]⟩,⟨[fr75,fr76,fr1,fr2,fr3,fr70,fr5,fr71,fr72,fr17,fr73,fr8,fr74,fr77,fr78],[2,(-38),168426678,99,25604162,10000000000,221332012,121836730,195727949,130874854,37552580,(-109088400),10121898,58410566,9735088]⟩,⟨[fr75,fr76,fr1,fr30,fr79,fr68,fr70,fr5,fr71,fr7,fr80,fr72,fr17,fr81,fr82],[1,(-200038),97015420,12802081,6401090,37979362,5000000000,72259763,60918365,29205283,5060949,78660853,122619960,(-24731163),4867544]⟩,⟨[fr75,fr76,fr1,fr70,fr5,fr71,fr80,fr13,fr72,fr17,fr73,fr83,fr81,fr77,fr78],[4,(-8696219),388061680,20000000000,237830332,243673460,20243796,102417044,289039052,261749708,228730132,51208720,(-28939939),116821132,19470176]⟩,⟨[fr75,fr76,fr59,fr1,fr70,fr90,fr34,fr71,fr7,fr80,fr13,fr73,fr83,fr91,fr82],[4,(-10632751),261749708,388061680,19843520786,156479214,27289344,243673460,116821132,20243796,653205804,490479840,340247772,108757251,19470176]⟩]
private theorem frk6:FQ.allOk 14 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr75,fr76,fr59,fr1,fr70,fr71,fr80,fr13,fr72,fr17,fr73,fr83,fr91,fr77,fr78],[2,(-5136962),59457583,194030840,10000000000,121836730,10121898,170123688,85061943,71417271,173822649,85061943,15258822,58410566,9735088]⟩,⟨[fr75,fr76,fr59,fr1,fr3,fr70,fr34,fr71,fr7,fr80,fr13,fr73,fr83,fr92,fr93],[4,(-80449650),261749708,231582466,156479214,20000000000,340247772,243673460,116821132,20243796,653205804,21042198,496726986,108757251,19470176]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr2,fr3,fr4,fr5,fr34,fr6,fr7,fr31,fr263],[3,(-71112122),672749806,59375902,154252033,171906734,278765540,15119203350,200084676,212429220,59601675,100084230,2301495,68810627]⟩,⟨[fr262,fr85,fr59,fr1,fr4,fr5,fr34,fr64,fr6,fr7,fr31,fr66,fr264,fr265],[1,(-767165),57332137,317171782,5039734450,566893835,327862745,243145938,19867225,33361410,767165,134426349,278765540,69984971]⟩,⟨[fr262,fr85,fr1,fr27,fr2,fr3,fr4,fr175,fr6,fr7,fr31,fr266,fr11,fr9],[1,(-767165),234145919,31625377,77094212,83025863,5037677026,2057424,19867225,33361410,767165,13040892,29687951,130185642]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr5,fr34,fr6,fr7,fr31,fr266,fr19],[3,(-2301495),672749806,59375902,154252033,278765540,15119203350,200084676,212429220,59601675,100084230,2301495,68810627,171906734]⟩,⟨[fr262,fr85,fr1,fr27,fr2,fr3,fr4,fr175,fr6,fr7,fr31,fr266,fr14,fr138],[2,(-1534330),403199017,193436396,24002782,231144547,10075354052,4114848,39734450,66722820,1534330,91174605,135902561,130185642]⟩,⟨[fr262,fr85,fr1,fr27,fr2,fr3,fr4,fr175,fr6,fr7,fr31,fr9,fr270,fr139],[1,(-767165),247186811,5543593,103175996,69984971,5037677026,2057424,19867225,33361410,767165,182349210,68810627,26081784]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr2,fr3,fr4,fr175,fr6,fr7,fr31,fr266,fr271],[1,(-767165),212448312,43395214,75020591,33698998,104723470,5037677026,2057424,19867225,33361410,767165,34738499,35404870]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr175,fr6,fr7,fr31,fr266,fr14,fr21],[1,(-767165),212448312,43395214,108719589,104723470,5037677026,2057424,19867225,33361410,767165,51587998,85953367,16849499]⟩,⟨[fr262,fr85,fr59,fr1,fr30,fr27,fr3,fr4,fr64,fr6,fr7,fr31,fr32,fr272],[1,(-31017686),226257082,277437332,303351294,104604741,39734450,5039734450,4114848,19867225,33361410,767165,159562190,30250521]⟩,⟨[fr262,fr85,fr1,fr12,fr30,fr27,fr4,fr175,fr6,fr7,fr31,fr38,fr39,fr273,fr274],[1,(-140737107),38406242,207955800,112713814,144339191,5037677026,2057424,19867225,33361410,279532705,(-139382770),139382770,69397799,175002372]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr7,fr47,fr39,fr273,fr275,fr9],[12,542813366,2456428349,241339433,375532772,872819635,60476813400,49378176,238406700,400336920,2301495,238406700,271406683,686092606,811846179]⟩,⟨[fr262,fr85,fr1,fr30,fr4,fr34,fr16,fr7,fr49,fr47,fr39,fr168,fr275,fr51,fr276],[52,800627128,7613241424,1560056332,262066191400,213972096,1033095700,1734793320,1126405495,9973145,4439845620,138783624,1193626718,3267966296,800627128]⟩,⟨[fr262,fr85,fr59,fr1,fr30,fr4,fr34,fr16,fr41,fr66,fr38,fr275,fr44,fr51,fr277],[1,416793973,624225972,317171782,44982357,5039734450,4114848,19867225,33361410,413191889,278765540,521911478,523402505,258898315,69984971]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr49,fr47,fr39,fr273,fr275,fr54],[36,197571712,8084719240,1439452492,2386987408,1903024712,181430440200,148134528,715220100,1145460279,207072945,715220100,98785856,397551806,400336920]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr49,fr47,fr39,fr273,fr275,fr55],[12,(-1238944576),2546633480,331544564,736353296,782614504,60476813400,49378176,238406700,270615393,2301495,238406700,181201552,325272082,400336920]⟩,⟨[fr262,fr85,fr1,fr30,fr70,fr27,fr4,fr175,fr6,fr41,fr47,fr42,fr280,fr44,fr193],[3,(-1361430058),951515346,1386867282,1048725840,1679116001,15113031078,6172272,59601675,100084230,167259324,349575280,209954913,(-831649549),2037051162]⟩,⟨[fr262,fr85,fr1,fr4,fr175,fr6,fr41,fr66,fr49,fr47,fr280,fr44,fr172,fr10],[1,(-57624702),317171782,5037677026,2057424,19867225,33361410,112713814,87393820,38274344,69984971,118968801,84739078,229623793]⟩,⟨[fr262,fr85,fr1,fr27,fr4,fr175,fr6,fr41,fr38,fr42,fr280,fr44,fr9,fr172,fr138],[3,(-74635154),951515346,154252033,15113031078,6172272,59601675,100084230,836296620,278765540,209954913,455145355,1386867282,106858806,338141442]⟩,⟨[fr262,fr85,fr1,fr4,fr175,fr16,fr41,fr38,fr280,fr44,fr9,fr201,fr196,fr20,fr139],[1,346809002,317171782,5037677026,2057424,278765540,33361410,278765540,69984971,523402505,462289094,258898315,521911478,413191889,166051726]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr4,fr175,fr46,fr7,fr47,fr42,fr280,fr9,fr172,fr179],[4,(-839819652),1268687128,1117591057,1019545803,20150708104,8229696,666735801,133445640,223012432,222245267,279939884,731565319,1252937578,746204701]⟩,⟨[fr262,fr85,fr1,fr4,fr175,fr16,fr41,fr66,fr38,fr47,fr280,fr44,fr9,fr173,fr10],[1,36131024,317171782,5037677026,2057424,19867225,33361410,92846589,19867225,51779663,69984971,212724527,369442505,55894511,42112341]⟩,⟨[fr262,fr85,fr1,fr4,fr175,fr16,fr41,fr38,fr47,fr280,fr44,fr9,fr173,fr281,fr20],[5,737734654,1585858910,25188385130,10287120,563569070,166807050,563569070,166051726,349924855,1620702169,2311445470,1115091856,464232945,903597363]⟩,⟨[fr262,fr85,fr1,fr30,fr4,fr175,fr46,fr41,fr66,fr47,fr42,fr280,fr44,fr9,fr282],[3,(-3395950),951515346,349915067,15113031078,6172272,30200259,100084230,18426634,167259324,10066753,209954913,526384559,1018525581,89801934]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr4,fr175,fr16,fr41,fr38,fr49,fr280,fr44,fr50,fr51],[3,(-3395950),951515346,23756300,326158767,15113031078,6172272,59601675,100084230,314385142,521911478,209954913,526384559,(-724534930),254783467]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr49,fr47,fr42,fr39,fr280,fr52],[136,(-1708255659),31322252870,6543170580,9437919646,6083965524,685403885200,559619328,2701942600,4993594216,1214581343,54209793,2864571979,569418553,(-4537151760)]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr4,fr175,fr6,fr38,fr49,fr42,fr39,fr53,fr54,fr283],[3,(-738481929),531605520,338141442,363857371,15113031078,6172272,59601675,154205334,52226547,121386749,209954913,(-246160643),33361410,369040266]⟩,⟨[fr262,fr85,fr59,fr1,fr3,fr4,fr175,fr16,fr41,fr38,fr53,fr285,fr9,fr201,fr20],[1,343839447,26081784,247186811,69984971,5037677026,2057424,68810627,33361410,68810627,103492679,171986623,182349210,48943402,63267034]⟩,⟨[fr262,fr85,fr1,fr3,fr4,fr175,fr41,fr66,fr38,fr53,fr285,fr9,fr179,fr286,fr139],[1,343839447,247186811,69984971,5037677026,2057424,33361410,63267034,68810627,103492679,171986623,119082176,19867225,68810627,89348818]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr175,fr38,fr53,fr54,fr287,fr9,fr179,fr288],[5,(-668995),1063947432,213564326,543597945,521911478,25188385130,10287120,(-171906734),(-458853993),55602350,171986623,10235232,99336125,171906734]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr4,fr34,fr16,fr49,fr47,fr39,fr54,fr285,fr51,fr289],[36,691500992,6181694528,1439452492,483962696,181430440200,148134528,715220100,1145460279,207072945,2618244812,400336920,397551806,1903024712,98785856]⟩]
private theorem frk7:FQ.allOk 14 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr262,fr85,fr1,fr27,fr4,fr175,fr16,fr41,fr38,fr49,fr53,fr50,fr51,fr21,fr290],[1,(-133799),317171782,108719589,5037677026,2057424,19867225,33361410,98460034,166051726,162791493,(-201917810),78592809,4751260,65233711]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr41,fr49,fr47,fr42,fr39,fr291],[136,(-587615217),31322252870,6543170580,9437919646,6083965524,685403885200,559619328,2701942600,4537151760,4993594216,1214581343,54209793,2864571979,569418553]⟩,⟨[fr262,fr85,fr1,fr30,fr27,fr3,fr4,fr34,fr16,fr41,fr49,fr47,fr42,fr39,fr55],[51,(-1145660855),11369023725,2403446154,3497350856,2331729885,257026456950,209857248,1013228475,1132013357,1671626577,367543080,74758387,1237503636,569418553]⟩,⟨[fr293,fr85,fr59,fr1,fr3,fr4,fr5,fr64,fr7,fr31,fr32,fr61,fr266,fr11],[2,(-40),158760592,299692344,358530208,9910221668,478817734,191527110,164593610,40,195686044,44889166,2409469,120287526]⟩,⟨[fr293,fr85,fr59,fr1,fr12,fr27,fr3,fr4,fr5,fr7,fr31,fr61,fr266,fr14],[2,(-40),158760592,106085767,774426308,191527110,552136785,9910221668,287290624,164593610,40,44889166,196016046,264846161]⟩,⟨[fr293,fr85,fr59,fr1,fr27,fr3,fr4,fr5,fr34,fr7,fr31,fr32,fr61,fr272],[2,(-68830155),158760592,370931928,191527110,287290624,9910221668,572248960,284958336,164593610,40,529692322,44889166,68830115]⟩,⟨[fr293,fr85,fr65,fr12,fr27,fr3,fr4,fr5,fr46,fr7,fr31,fr38,fr39,fr273,fr274],[2,(-227438734),203649692,864204772,191527176,287290558,9910221668,287290624,44889166,164593610,664360058,(-332180009),287290843,218460662,287290909]⟩,⟨[fr293,fr85,fr59,fr1,fr12,fr68,fr3,fr4,fr5,fr46,fr7,fr31,fr38,fr273,fr275],[6,466847170,1185530762,538214296,1443450944,158,1436453360,29730665004,861871872,134667498,493780830,269335116,(-134667498),368091143,574581488]⟩,⟨[fr293,fr85,fr59,fr1,fr4,fr5,fr46,fr41,fr66,fr38,fr47,fr42,fr280,fr44,fr9],[2,(-8977933),299413352,658222552,9910221668,287290624,44889166,164593610,383054218,(-44888926),287290624,80,356120739,894790674,1051066614]⟩,⟨[fr293,fr85,fr59,fr1,fr4,fr5,fr46,fr41,fr38,fr49,fr47,fr280,fr44,fr51,fr67],[2,(-8977933),155379246,658222552,9910221668,287290624,44889166,164593610,194130946,358530208,167780608,356120739,894790674,239020112,144034106]⟩,⟨[fr293,fr85,fr59,fr1,fr68,fr3,fr4,fr5,fr46,fr49,fr47,fr42,fr39,fr280,fr52],[40,(-1234454175),4061509039,5476917289,666385012,5734326359,198204433360,5745812480,897783320,459674105,1447763922,624795672,976603696,411484725,(-3291872200)]⟩,⟨[fr293,fr85,fr59,fr1,fr3,fr4,fr5,fr46,fr49,fr47,fr42,fr39,fr53,fr54,fr283],[30,(-3492518424),2234725932,2679055032,3489338922,148653325020,4309359360,673337490,36142035,962377524,841936551,1852472163,(-1164172808),822968050,1746257112]⟩,⟨[fr293,fr85,fr59,fr1,fr12,fr3,fr4,fr5,fr46,fr38,fr42,fr39,fr54,fr287,fr285],[6,550638536,886269199,837475385,246405640,1137191797,29730665004,861871872,134667498,763116480,299261405,237,164593610,68829817,275319688]⟩,⟨[fr293,fr85,fr59,fr1,fr68,fr3,fr4,fr5,fr46,fr41,fr49,fr47,fr42,fr39,fr291],[40,(-411490325),4061509039,5476917289,666385012,5734326359,198204433360,5745812480,897783320,3291872200,459674105,1447763922,624795672,976603696,411484725]⟩,⟨[fr293,fr85,fr59,fr1,fr68,fr3,fr4,fr5,fr46,fr41,fr49,fr47,fr42,fr39,fr55],[10,(-548647700),1035951496,1184061196,194028568,1454155826,49551108340,1436453120,224445830,548644900,12047345,320792508,183631233,326447869,274323150]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr94,fr76,fr1,fr30,fr25,fr27,fr3,fr70,fr5,fr34,fr71,fr74,fr95,fr96,fr97,fr98],[1,(-27935193),73320112,35662618,51534036,101100045,23695308,5000000000,199857914,284919857,60918365,29205283,5060949,62201406,4867544,46555845]⟩,⟨[fr94,fr76,fr59,fr1,fr27,fr3,fr70,fr5,fr34,fr106,fr74,fr95,fr96,fr107,fr108,fr98],[2,(-29308045),23949153,112284200,106925701,81746640,10000000000,333616968,503740854,121836730,58410566,10121898,219677201,8589006,9735088,32193325]⟩,⟨[fr94,fr76,fr59,fr1,fr27,fr3,fr70,fr5,fr34,fr106,fr74,fr95,fr110,fr96,fr111,fr108],[1,(-7146366),28071239,56142100,69559513,40873320,5000000000,166808484,251870427,60918365,29205283,5060949,32193325,93741938,(-4294503),4867544]⟩,⟨[fr94,fr76,fr59,fr1,fr30,fr27,fr3,fr70,fr34,fr106,fr74,fr95,fr110,fr96,fr112,fr108],[1,(-11440869),194879723,56142100,166808484,69559513,40873320,5000000000,85061943,60918365,29205283,5060949,32193325,93741938,4294503,4867544]⟩,⟨[fr94,fr76,fr1,fr2,fr3,fr70,fr90,fr64,fr106,fr74,fr119,fr135,fr136,fr137,fr9,fr11],[1,(-145266),74825194,97864024,22190226,4990187742,9812258,65437427,60918365,29205283,(-54544200),5060949,4867544,32193325,326602803,56049282]⟩,⟨[fr94,fr76,fr27,fr2,fr3,fr70,fr90,fr106,fr74,fr119,fr135,fr136,fr137,fr9,fr14,fr138],[2,(-290532),299300776,27302126,194030840,9914938057,85061943,121836730,58410566,190212376,10121898,9735088,64386650,54604054,336852600,168425922]⟩,⟨[fr94,fr76,fr1,fr27,fr2,fr3,fr70,fr90,fr106,fr74,fr119,fr135,fr136,fr137,fr9,fr139],[2,(-290532),112284200,74732376,251870526,81746640,9914938057,85061943,121836730,58410566,(-34356024),10121898,9735088,64386650,503740854,56142478]⟩,⟨[fr94,fr76,fr59,fr1,fr3,fr70,fr5,fr34,fr106,fr74,fr119,fr135,fr136,fr137,fr19,fr11],[1,(-145266),65437427,74825194,22190226,5000000000,241540860,326602803,60918365,29205283,(-54544200),5060949,4867544,32193325,163301451,56049282]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr3,fr70,fr34,fr106,fr74,fr114,fr135,fr136,fr137,fr19,fr14],[7,(-1016862),332871658,353784472,668500774,346236282,35000000000,595433601,426428555,204436981,143345687,35426643,34072808,225353275,474609383,610406187]⟩,⟨[fr94,fr76,fr1,fr30,fr70,fr90,fr106,fr74,fr49,fr194,fr137,fr108,fr195,fr86,fr9,fr10],[2,(-2062692),194030840,25604162,9914938057,85061943,121836730,58410566,182643225,12519339,114464006,9735088,(-49462326),10121898,74550352,301564224]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr70,fr90,fr106,fr74,fr194,fr137,fr108,fr195,fr86,fr9,fr173],[2,144051888,194030840,25604162,9335064,9914938057,85061943,121836730,58410566,49047984,260578586,9735088,(-49462326),10121898,805123252,219171870]⟩,⟨[fr218,fr59,fr1,fr3,fr4,fr64,fr6,fr7,fr74,fr72,fr17,fr83,fr86,fr146,fr61],[2,364598897,146310119,261487745,9594251508,12066758,30291678,609413188,292518370,304015259,651229765,504919648,61961556,48753056,233165924]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr84,fr85,fr1,fr30,fr4,fr5,fr34,fr6,fr7,fr86,fr87,fr72,fr17,fr88,fr89,fr61],[1,(-15196113),97015420,57182533,5000000000,27879311,31578272,22190226,60918365,29205283,5060949,40681491,122619960,24731163,4867544,22190226]⟩,⟨[fr99,fr100,fr59,fr1,fr70,fr27,fr3,fr71,fr5,fr34,fr4,fr101,fr86,fr102,fr103,fr104,fr105],[1,(-7146366),10893227,47553094,25767018,80311218,49462326,5000000000,132452460,217514403,19340711,41577654,29205283,5060949,82990233,4867544,25767018]⟩,⟨[fr99,fr100,fr59,fr1,fr30,fr70,fr27,fr3,fr71,fr34,fr4,fr101,fr86,fr102,fr103,fr109,fr105],[1,(-7146366),143345687,47553094,132452460,25767018,80311218,49462326,5000000000,85061943,19340711,41577654,29205283,5060949,82990233,4867544,25767018]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr3,fr70,fr5,fr34,fr71,fr74,fr77,fr119,fr120,fr121,fr122,fr123],[2,(-172112233),112284200,195728048,326602902,81746640,10000000000,137888920,308012806,121836730,58410566,317517672,(-34356024),10121898,115813365,9735088,125935263]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr3,fr70,fr5,fr34,fr71,fr74,fr77,fr119,fr127,fr128,fr129,fr123],[2,(-85890942),112284200,195728048,326602902,81746640,10000000000,137888920,308012806,121836730,58410566,317517672,(-34356024),125935263,10121898,9735088,125935263]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr3,fr70,fr5,fr34,fr71,fr74,fr77,fr119,fr120,fr133,fr134,fr123],[2,(-28101295),112284200,195728048,326602902,81746640,10000000000,137888920,308012806,121836730,58410566,317517672,(-34356024),10121898,115813365,9735088,125935263]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr3,fr70,fr5,fr34,fr106,fr74,fr119,fr120,fr149,fr150,fr123,fr151],[2,(-33407501),112284200,195728048,326602902,81746640,10000000000,137888920,308012806,121836730,58410566,(-34356024),10121898,53981646,9735088,125935263,96343189]⟩,⟨[fr94,fr76,fr1,fr30,fr27,fr3,fr70,fr34,fr64,fr74,fr119,fr130,fr149,fr150,fr155,fr156,fr157],[2,(-69022940),112284200,848325,269612099,81746640,10000000000,113133083,56990803,58410566,(-34356024),194879723,53981646,9735088,10121898,19470176,(-121836730)]⟩,⟨[fr94,fr76,fr1,fr27,fr2,fr3,fr70,fr90,fr64,fr74,fr119,fr150,fr155,fr156,fr158,fr159,fr9],[3,(-1751784),168426300,112098564,293592072,122619960,14914513944,85486056,84213717,87615849,(-51534036),14602632,15182847,29205264,(-20054104),60918365,755611281]⟩,⟨[fr94,fr76,fr59,fr1,fr27,fr3,fr70,fr5,fr34,fr74,fr119,fr150,fr155,fr156,fr158,fr159,fr19],[3,(-1751784),84213717,168426300,112098564,122619960,15000000000,500425452,755611281,87615849,(-51534036),14602632,15182847,29205264,(-20054104),60918365,377805789]⟩,⟨[fr94,fr76,fr1,fr27,fr2,fr3,fr70,fr34,fr64,fr106,fr74,fr119,fr130,fr150,fr155,fr156,fr160],[2,(-109131148),112284200,269612099,848325,81746640,10000000000,113981408,56142478,67855084,58410566,(-34356024),194879723,9735088,10121898,19470176,53981646]⟩,⟨[fr99,fr100,fr65,fr30,fr70,fr27,fr71,fr34,fr4,fr86,fr113,fr161,fr162,fr39,fr109,fr163,fr146],[16,(-478189950),596293532,987747720,143360481,1538553090,80000000000,1360991088,974693840,467284528,945474174,(-1217630607),43260411,1074270126,77880704,141436455,80975184]⟩,⟨[fr99,fr100,fr65,fr30,fr70,fr27,fr71,fr34,fr4,fr86,fr102,fr113,fr161,fr162,fr39,fr109,fr164],[16,(-255778311),596293532,987747720,143360481,1538553090,80000000000,1360991088,974693840,467284528,80975184,945474174,(-1217630607),43260411,1074270126,77880704,141436455]⟩,⟨[fr99,fr100,fr65,fr30,fr70,fr27,fr71,fr34,fr4,fr86,fr113,fr161,fr162,fr39,fr109,fr165,fr146],[16,(-195317040),596293532,987747720,143360481,1538553090,80000000000,1360991088,974693840,467284528,945474174,(-1217630607),43260411,1074270126,77880704,141436455,80975184]⟩,⟨[fr99,fr100,fr30,fr70,fr27,fr71,fr34,fr4,fr86,fr102,fr113,fr161,fr162,fr49,fr39,fr126,fr166],[5,(-35071307),85061088,16848891,573968705,25000000000,425309715,304591825,146026415,25304745,53216432,(-259387441),4201792,149073383,242538550,24337720,(-2386540)]⟩,⟨[fr99,fr100,fr30,fr27,fr2,fr3,fr71,fr34,fr4,fr86,fr102,fr161,fr162,fr49,fr39,fr167,fr168],[5,(-47708415),92868548,523999818,54741967,9546160,25000000000,425309715,304591825,146026415,25304745,(-232779225),38404303,142348438,237765470,24337720,4986245]⟩,⟨[fr99,fr100,fr65,fr30,fr27,fr71,fr169,fr170,fr4,fr86,fr102,fr113,fr161,fr39,fr117,fr171,fr172],[10,(-311941061),519479732,910934874,1309263744,49969841783,30158217,263434332,609183650,292052830,50609490,1085385696,(-1008251298),744816966,48675440,125096853,421066200]⟩,⟨[fr99,fr100,fr65,fr27,fr3,fr71,fr169,fr4,fr101,fr86,fr102,fr161,fr39,fr117,fr171,fr9,fr173],[4,149243057,504,261749204,51208828,19829876114,170123886,208080056,35593404,116821132,20243796,(-168426678),168426678,19470176,10893101,782912804,223029922]⟩,⟨[fr99,fr100,fr27,fr3,fr71,fr34,fr4,fr101,fr86,fr102,fr161,fr188,fr39,fr117,fr171,fr189,fr9],[4,149242805,261749204,51208324,20000000000,340247772,208079048,35594412,116821132,20243796,(-168425166),504,168426678,19470176,10892849,223029418,442667048]⟩,⟨[fr99,fr100,fr59,fr1,fr30,fr3,fr71,fr34,fr101,fr86,fr102,fr161,fr190,fr117,fr171,fr189,fr51],[5,562957718,1198595743,318076688,983507172,167000412,25000000000,425309715,304591825,146026415,25304745,112098564,385163753,24337720,(-40155609),816507255,112098564]⟩,⟨[fr99,fr100,fr1,fr30,fr70,fr27,fr71,fr169,fr101,fr86,fr191,fr188,fr190,fr109,fr192,fr146,fr193],[6,(-2788337344),582092520,2492182242,2415369756,4053621452,29744814171,255185829,365510190,175231698,147143952,805123252,(-2438757250),29205264,(-148386978),30365694,4173223902]⟩,⟨[fr99,fr100,fr59,fr1,fr71,fr169,fr101,fr86,fr161,fr190,fr109,fr192,fr146,fr9,fr196,fr197,fr20],[2,438339792,219635758,194030840,9914938057,85061943,121836730,58410566,245239920,554866490,9735088,(-49462326),10121898,830727414,660603726,245239920,334000824]⟩,⟨[fr99,fr100,fr1,fr27,fr71,fr169,fr101,fr86,fr161,fr188,fr190,fr109,fr192,fr146,fr9,fr138,fr198],[2,(-2062692),194030840,216502281,9914938057,85061943,121836730,58410566,245239920,110100621,114464006,9735088,(-49462326),10121898,830727414,110666105,85061943]⟩,⟨[fr99,fr100,fr59,fr1,fr71,fr5,fr34,fr101,fr86,fr161,fr49,fr190,fr109,fr192,fr146,fr51,fr173],[1,107836288,54151075,97015420,5000000000,107634548,192696491,60918365,29205283,66953156,55666804,166099637,4867544,(-24731163),5060949,66953156,163301451]⟩,⟨[fr99,fr100,fr1,fr30,fr27,fr71,fr169,fr34,fr101,fr86,fr102,fr49,fr188,fr39,fr190,fr109,fr211],[4,(-20209545),237829612,51208324,553051092,19954503822,45496178,249255416,243673460,116821132,20243796,265131738,25038678,75116034,28618588,19470176,(-61366635)]⟩,⟨[fr99,fr100,fr1,fr30,fr70,fr27,fr71,fr34,fr101,fr86,fr102,fr161,fr49,fr188,fr39,fr109,fr212],[16,(-269067544),865462684,256828928,51995632,2131590148,80000000000,1360991088,974693840,467284528,80975184,18135500,913607806,137841050,343392018,77880704,224002599]⟩,⟨[fr99,fr100,fr30,fr27,fr3,fr71,fr34,fr64,fr86,fr102,fr113,fr161,fr162,fr49,fr39,fr213,fr214],[5,(-191908690),142624270,524997067,9546160,25000000000,371564997,53744718,146026415,25304745,314564315,(-237765470),34415307,143345687,237765470,(-304591825),24337720]⟩,⟨[fr99,fr100,fr30,fr27,fr3,fr71,fr34,fr64,fr86,fr102,fr161,fr162,fr49,fr39,fr215,fr216,fr214],[15,(-1549336485),427872810,1574991201,28638480,75000000000,1114694991,161234154,438079245,75914235,(-713296410),103245921,430037061,713296410,(-639101120),304591825,73013160]⟩,⟨[fr99,fr100,fr30,fr27,fr2,fr3,fr71,fr34,fr86,fr102,fr113,fr161,fr162,fr49,fr39,fr217,fr214],[5,(-1105684165),88879552,524997067,53744718,9546160,25000000000,425309715,146026415,25304745,9972490,(-237765470),34415307,143345687,237765470,304591825,24337720]⟩,⟨[fr219,fr85,fr59,fr1,fr3,fr4,fr64,fr6,fr7,fr72,fr17,fr73,fr146,fr31,fr89,fr61],[2,(-34),112139073,398769943,9027921,9594251508,516986406,30291678,609413188,51555435,398769941,1009839296,61961556,292518370,48753056,233165924]⟩,⟨[fr219,fr85,fr59,fr1,fr68,fr4,fr220,fr6,fr7,fr86,fr87,fr72,fr17,fr221,fr222,fr61],[4,(-9),206222304,815595728,1021817464,19188503016,535042248,310048638,1218826376,585036740,123923112,85055028,2871386000,(-513947569),97506112,715797130]⟩,⟨[fr219,fr85,fr59,fr1,fr3,fr4,fr64,fr6,fr7,fr87,fr72,fr17,fr221,fr31,fr89,fr61],[2,(-64268390),364598897,146310119,261487745,9594251508,12066758,282751502,609413188,61961556,304015259,651229765,(-126229912),292518370,48753056,485625748]⟩]
private theorem frk10:FQ.allOk 16 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr219,fr85,fr59,fr1,fr68,fr4,fr34,fr220,fr6,fr7,fr86,fr87,fr17,fr88,fr89,fr61],[4,(-318935354),121167276,815595728,936762436,19188503016,170110056,535042248,352576152,1218826376,585036740,123923112,2871386000,513947569,97506112,758324644]⟩,⟨[fr219,fr85,fr27,fr3,fr4,fr175,fr223,fr7,fr86,fr87,fr13,fr83,fr224,fr222,fr61,fr225],[2,(-346458307),1027895420,407797864,9390352574,203898934,212299408,609413188,292518370,61961556,1325249572,2413728350,603432087,48753056,202874246,1385833210]⟩,⟨[fr219,fr85,fr59,fr1,fr3,fr4,fr175,fr7,fr86,fr87,fr73,fr224,fr222,fr61,fr9,fr226],[2,241827941,1027895420,60583358,347214506,9284202870,310048638,609413188,292518370,61961556,394049482,15145839,48753056,202874246,779484040,967311782]⟩,⟨[fr219,fr85,fr59,fr1,fr3,fr4,fr46,fr7,fr86,fr87,fr72,fr73,fr83,fr224,fr222,fr51,fr22],[1,(-11962484),185316138,70138370,133760562,4797125754,101437123,304706594,146259185,30980778,155024319,316564814,491659127,140449374,24376528,101437123,328631572]⟩,⟨[fr219,fr85,fr59,fr1,fr27,fr4,fr64,fr7,fr87,fr13,fr73,fr224,fr31,fr89,fr61],[4,(-79975887),291277332,815595728,524318956,19188503016,1240194552,1218826376,123923112,170110056,2871386000,203898931,585036740,97506112,405748492]⟩,⟨[fr219,fr85,fr59,fr27,fr3,fr4,fr34,fr7,fr86,fr87,fr13,fr73,fr83,fr227,fr228,fr61],[4,(-318935354),682274236,1373516604,815595728,19188503016,1240194552,1218826376,585036740,123923112,561106960,424598816,2055790280,513947569,97506112,405748492]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr99,fr100,fr1,fr30,fr70,fr27,fr3,fr71,fr5,fr34,fr4,fr86,fr113,fr114,fr115,fr116,fr117,fr118],[20,(-587704963),951061880,778018256,1511223156,3266029020,989246520,100000000000,543187216,2244426076,1218367300,584105660,1160212512,331960932,101218980,276586809,97350880,377805789]⟩,⟨[fr99,fr100,fr1,fr30,fr70,fr27,fr3,fr71,fr5,fr34,fr4,fr86,fr113,fr114,fr124,fr125,fr126,fr118],[20,(-607038894),951061880,778018256,1511223156,3266029020,989246520,100000000000,543187216,2244426076,1218367300,584105660,1160212512,331960932,377805789,101218980,97350880,377805789]⟩,⟨[fr99,fr100,fr1,fr30,fr70,fr27,fr2,fr3,fr71,fr34,fr4,fr86,fr114,fr130,fr115,fr131,fr132,fr118],[4,(-37111289),190212376,39582400,186223380,649513900,3691904,197849304,20000000000,340247772,243673460,116821132,27718436,189676848,20243796,26312049,19470176,46555845]⟩,⟨[fr99,fr100,fr1,fr30,fr70,fr27,fr3,fr71,fr34,fr101,fr86,fr114,fr130,fr146,fr115,fr147,fr148,fr118],[12,(-557599629),570637128,140898624,580821564,1959617412,593547912,60000000000,1020743316,731020380,350463396,90539116,543187216,32347053,28384335,775323228,58410528,145205391]⟩,⟨[fr174,fr85,fr30,fr27,fr3,fr4,fr175,fr46,fr7,fr146,fr176,fr31,fr38,fr39,fr177,fr178,fr9,fr179],[10,(-17194721),223028662,1323464036,351053252,49574690285,425309715,446061104,609183650,292052830,50609490,580106256,(-755611578),309550474,48675440,82990233,1288193504,446061104]⟩,⟨[fr174,fr85,fr1,fr4,fr175,fr16,fr41,fr146,fr66,fr38,fr44,fr199,fr43,fr200,fr9,fr196,fr201,fr139],[2,438339792,194030840,9914938057,85061943,245239920,121836730,58410566,334000824,245239920,554866490,9735088,(-49462326),10121898,496726590,660603726,245239920,553636582]⟩,⟨[fr174,fr85,fr1,fr30,fr27,fr4,fr175,fr46,fr41,fr146,fr38,fr42,fr199,fr43,fr200,fr9,fr179,fr172],[4,(-233053396),388061680,393028219,719164577,19829876114,170123886,341819895,243673460,116821132,490479840,277433245,19470176,(-98924652),20243796,1268426609,341819895,343392018]⟩,⟨[fr229,fr85,fr59,fr1,fr25,fr27,fr3,fr4,fr5,fr34,fr7,fr146,fr176,fr230,fr231,fr61,fr232],[1,(-91922122),299453887,1,106149707,214493823,203898931,4797125754,352576152,662624790,304706594,146259185,30980778,269162068,24376528,101437123,244785501]⟩,⟨[fr229,fr85,fr59,fr65,fr70,fr3,fr4,fr34,fr46,fr7,fr41,fr146,fr176,fr230,fr233,fr231,fr61,fr234],[4,(-533639028),2336344320,352576148,236871432,1168171876,19188503016,1240194552,396258196,526801624,692024752,585036740,123923112,1934623564,70138369,97506112,9490296,633129628]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr5,fr34,fr7,fr146,fr176,fr230,fr107,fr199,fr61,fr232],[12,(-1527664292),3593446656,424598816,2149327048,2871386000,57565509048,2532518512,6253102168,3656479128,1755110220,371769336,3654543644,106149707,292518336,1217245476,2937426012]⟩,⟨[fr229,fr85,fr59,fr65,fr70,fr3,fr4,fr34,fr46,fr7,fr41,fr146,fr176,fr230,fr235,fr199,fr61,fr234],[4,(-463500659),2336344320,352576148,236871432,1168171876,19188503016,1240194552,396258196,526801624,692024752,585036740,123923112,1934623564,70138369,97506112,9490296,633129628]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr5,fr34,fr41,fr146,fr230,fr236,fr200,fr199,fr61,fr232],[12,(-283493478),5421686220,424598816,321087484,2871386000,57565509048,2532518512,6253102168,3656479128,1755110220,5482783208,(-106149707),371769336,292518336,1217245476,1109186448]⟩,⟨[fr229,fr85,fr59,fr65,fr30,fr70,fr3,fr4,fr34,fr46,fr41,fr146,fr230,fr236,fr200,fr199,fr61,fr234],[12,(-234852146),7535834584,794327632,1053603248,578913890,3241114816,57565509048,3720583656,530272558,3656479128,1755110220,5803870692,78714701,371769336,292518336,686972918,1109186448]⟩,⟨[fr229,fr85,fr59,fr1,fr30,fr27,fr4,fr34,fr41,fr146,fr176,fr237,fr238,fr230,fr239,fr199,fr61],[4,(-114793467),8905435332,815595728,4672687504,1433886644,19188503016,1240194552,1218826376,585036740,123923112,2871386000,739457632,500736920,513947569,97506112,405748492]⟩,⟨[fr229,fr85,fr59,fr65,fr2,fr3,fr4,fr64,fr41,fr146,fr119,fr130,fr249,fr250,fr44,fr61,fr9],[3,(-90),702572253,106149704,520821759,717846500,14391377262,930145914,914119782,438777555,(-106149707),197024741,92942334,73129584,554593224,304311369,1169226060]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr64,fr46,fr41,fr146,fr119,fr130,fr249,fr250,fr44,fr51,fr23],[3,(-90),1311194991,106149704,520821759,717846500,14391377262,930145914,304311369,914119782,438777555,(-106149707),781637771,92942334,73129584,554593224,304311369,544831467]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr4,fr34,fr64,fr46,fr7,fr146,fr31,fr38,fr42,fr39,fr199,fr256,fr200],[60,(-380120200),2399026272,23243356416,5856526832,287827545240,17738646168,864272112,6086227380,18282395640,8775551100,9155670280,(-10145148504),4559908348,17738646168,1462591680,1160109549,1858846680]⟩,⟨[fr229,fr85,fr65,fr27,fr3,fr4,fr175,fr34,fr46,fr7,fr146,fr176,fr31,fr38,fr42,fr39,fr199,fr257],[4,(-209015709),1818268792,462952864,51158472,18839823776,348679240,542836072,405748492,1218826376,585036740,123923112,1075283672,(-1156148488),180317676,1291353024,97506112,157308179]⟩,⟨[fr229,fr85,fr65,fr27,fr3,fr4,fr175,fr34,fr46,fr7,fr146,fr31,fr38,fr42,fr39,fr199,fr236,fr200],[4,(-175630642),1818268792,462952864,51158472,18839823776,348679240,542836072,405748492,1218826376,585036740,1075283672,(-1156148488),180317676,1291353024,97506112,157308179,123923112]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr4,fr34,fr64,fr46,fr7,fr146,fr176,fr31,fr38,fr49,fr42,fr39,fr246],[30,(-554786336),3519732234,9301459110,3701669782,143913772620,8869323084,432136056,3043113690,9141197820,4387775550,929423340,1484209676,(-2752355154),1160109549,2666657357,7709213535,731295840]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr4,fr34,fr64,fr46,fr7,fr146,fr38,fr49,fr42,fr39,fr258,fr200,fr61],[10,(-731295840),802191659,3100486370,1357574067,47971257540,2956441028,144045352,643318811,3047065940,1462591850,(-917451718),386703183,765201646,2569737845,243765280,309807780,371052419]⟩,⟨[fr229,fr85,fr65,fr12,fr70,fr27,fr3,fr4,fr175,fr46,fr7,fr146,fr176,fr31,fr38,fr177,fr178,fr172],[4,(-1386227131),1137684452,1900238664,2582706048,3906560928,1953280180,18568405740,620097276,405748492,1218826376,585036740,123923112,4018625072,(-2988454540),97506112,462692521,1971937364]⟩,⟨[fr229,fr85,fr59,fr65,fr4,fr175,fr46,fr7,fr146,fr176,fr31,fr38,fr39,fr177,fr178,fr9,fr201,fr173],[8,645787047,1136,4228648516,37136811480,1240194552,117067972,2437652752,1170073480,247846224,2177407900,(-3046987958),2929919986,195012224,437064855,106084168,694429012,939327142]⟩,⟨[fr229,fr85,fr65,fr12,fr27,fr3,fr4,fr175,fr46,fr7,fr146,fr176,fr31,fr38,fr39,fr177,fr178,fr179],[20,(-29354881),9632296988,1613443864,3757305728,1878651444,92842028700,3100486380,3110648516,6094131880,2925183700,619615560,8261501176,(-9026460608),5915812092,487530560,1327493923,1081906056]⟩,⟨[fr229,fr85,fr65,fr27,fr3,fr4,fr175,fr46,fr7,fr146,fr176,fr31,fr38,fr39,fr177,fr178,fr51,fr21],[20,(-29354881),10439018920,2547222830,265207580,92842028700,3100486380,2028742460,6094131880,2925183700,619615560,8261501176,(-9026460608),7125894990,487530560,1327493923,128176842,403360966]⟩,⟨[fr229,fr85,fr59,fr65,fr3,fr4,fr175,fr34,fr46,fr7,fr41,fr146,fr176,fr38,fr49,fr39,fr177,fr189],[2,662852656,1221344500,141153967,478943307,9471070644,123180864,373735548,202874246,106028200,503384988,292518370,61961556,(-237878508),131728801,35004262,48753056,932307520]⟩,⟨[fr229,fr85,fr1,fr70,fr27,fr4,fr170,fr46,fr41,fr146,fr49,fr47,fr42,fr44,fr199,fr43,fr200,fr193],[60,(-33604466866),12233935920,20305682040,59719879952,287827545240,6200972760,6086227380,18282395640,8775551100,20623064520,4489545096,10864294060,(-14407131376),1462591680,(-7709213535),1858846680,50543910744]⟩,⟨[fr229,fr85,fr1,fr70,fr4,fr175,fr46,fr41,fr146,fr49,fr47,fr42,fr44,fr199,fr43,fr200,fr10,fr172],[60,(-34844661418),12233935920,26506654800,278526086100,9301459140,6086227380,18282395640,8775551100,22173307710,4179496458,10864294060,(-15647325928),1462591680,(-7709213535),1858846680,62200269056,52404202572]⟩,⟨[fr229,fr85,fr59,fr1,fr4,fr175,fr41,fr146,fr49,fr47,fr44,fr199,fr43,fr200,fr201,fr10,fr173],[20,2870838274,10864294060,4077978640,92842028700,3100486380,6094131880,2925183700,7391102570,1393165486,9269950104,487530560,(-2569737845),619615560,2028742460,2626266252,4260520596]⟩,⟨[fr229,fr85,fr59,fr1,fr4,fr175,fr41,fr146,fr38,fr44,fr199,fr43,fr200,fr9,fr196,fr201,fr197,fr20],[4,5202407266,5044244812,815595728,18568405740,620097276,1218826376,585036740,2871386000,6482229632,97506112,(-513947569),123923112,5912882056,7794463536,405748492,2871386000,5859839972]⟩,⟨[fr229,fr85,fr59,fr1,fr27,fr4,fr175,fr41,fr146,fr38,fr42,fr44,fr199,fr43,fr200,fr9,fr201,fr198],[4,6098242,1147013044,815595728,635546308,18568405740,620097276,1218826376,585036740,2871386000,1299077256,1285920608,97506112,(-513947569),123923112,5912882056,405748492,1025845768]⟩,⟨[fr229,fr85,fr1,fr27,fr4,fr175,fr41,fr146,fr49,fr47,fr44,fr199,fr43,fr200,fr196,fr201,fr139],[20,2870838274,4077978640,2626266252,92842028700,3100486380,6094131880,2925183700,7391102570,1393165486,9269950104,487530560,(-2569737845),619615560,4260520596,2028742460,10864294060]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr229,fr85,fr59,fr1,fr27,fr4,fr175,fr46,fr41,fr146,fr38,fr42,fr44,fr199,fr43,fr200,fr9,fr179],[4,6098242,1147013044,815595728,635546308,18568405740,620097276,1025845768,1218826376,585036740,2871386000,1299077256,1285920608,97506112,(-513947569),123923112,5912882056,620097276]⟩,⟨[fr229,fr85,fr59,fr1,fr27,fr4,fr175,fr46,fr41,fr146,fr49,fr47,fr44,fr199,fr43,fr200,fr50,fr51],[4,6098242,2172858812,815595728,1661392076,18568405740,620097276,405748492,1218826376,585036740,2188307280,136615744,1285920608,97506112,(-513947569),123923112,(-2840347064),405748492]⟩,⟨[fr229,fr85,fr59,fr27,fr4,fr175,fr34,fr46,fr41,fr146,fr176,fr49,fr47,fr42,fr39,fr44,fr199,fr259],[12,(-132283985),5301330960,2951335024,56317777272,1247731776,1225120104,1217245476,3656479128,1755110220,371769336,2904987924,407797860,813546356,1223393592,595378912,292518336,(-930145911)]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr4,fr34,fr170,fr46,fr41,fr146,fr176,fr49,fr47,fr42,fr39,fr199,fr56],[52,(-3313875240),19938565648,1934981464,11045237568,249450539208,12825868032,1098887048,5274730396,15844742888,7605477620,1611000456,9466814948,1810922832,4214160136,6268862964,1267579456,3546886915]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr64,fr146,fr176,fr38,fr49,fr39,fr57,fr52,fr260,fr61],[14,(-806367540),883336438,2688394791,1980514322,1652286127,67159760556,1495359636,2845321296,2047628590,433730892,(-1945346856),1202298907,1945346856,(-1302592000),(-4265892316),341271392,1420119722]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr4,fr34,fr64,fr146,fr176,fr38,fr49,fr42,fr39,fr53,fr54,fr260,fr61],[30,(-6707963208),476618544,9301459110,4716041012,143913772620,8869323084,432136056,4387775550,929423340,(-2752355154),1160109549,1652286127,7709213535,(-3520856636),3047065940,731295840,3043113690]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr64,fr41,fr146,fr176,fr38,fr49,fr39,fr55,fr260,fr61],[14,(-448251224),883336438,2688394791,1980514322,1652286127,67159760556,1495359636,2845321296,2963300316,2047628590,433730892,(-1945346856),1202298907,1945346856,1302592000,341271392,1420119722]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr229,fr85,fr59,fr65,fr70,fr27,fr3,fr4,fr34,fr64,fr46,fr7,fr146,fr31,fr114,fr240,fr241,fr177,fr242],[18,(-424273686),3761347558,955347345,3953621346,4798597726,4625528121,86348263572,1673667172,3907208312,1825868214,5484718692,2632665330,2746701084,1608047399,557654004,887218386,438777504,1444872390]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr7,fr146,fr31,fr119,fr130,fr240,fr241,fr177,fr61,fr243],[3,(-382169226),301290567,106149704,1450967673,717846500,14391377262,930145914,914119782,438777555,1194142194,(-106149707),316564814,92942334,572771466,73129584,304311369,665713800]⟩,⟨[fr229,fr85,fr59,fr65,fr70,fr27,fr3,fr4,fr34,fr64,fr46,fr7,fr146,fr31,fr114,fr244,fr245,fr246,fr242],[18,(-972264312),3761347558,955347345,3953621346,4798597726,4625528121,86348263572,1673667172,3907208312,1825868214,5484718692,2632665330,2746701084,1608047399,1444872390,557654004,438777504,1444872390]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr7,fr146,fr31,fr119,fr130,fr244,fr245,fr246,fr61,fr243],[3,(-48599262),301290567,106149704,1450967673,717846500,14391377262,930145914,914119782,438777555,1194142194,(-106149707),316564814,665713800,92942334,73129584,304311369,665713800]⟩,⟨[fr229,fr85,fr59,fr65,fr70,fr27,fr3,fr4,fr34,fr64,fr46,fr7,fr146,fr114,fr130,fr240,fr247,fr248,fr242],[12,(-588097515),2812754048,636898230,1720180536,2588687132,3083685414,57565509048,505400096,3215183560,1217245476,3656479128,1755110220,766842590,915567028,371769336,362587167,292518336,734356503]⟩,⟨[fr229,fr85,fr65,fr30,fr27,fr3,fr4,fr5,fr34,fr7,fr146,fr31,fr119,fr240,fr247,fr248,fr61,fr243],[3,(-53074957),106149704,15274247,1450967673,717846500,14391377262,617855381,1548001295,914119782,438777555,1827271822,(-106149707),92942334,731053873,73129584,304311369,823996207]⟩,⟨[fr229,fr85,fr59,fr65,fr70,fr27,fr3,fr4,fr34,fr64,fr46,fr7,fr146,fr114,fr130,fr240,fr251,fr252,fr242],[6,(-1008674700),1258077354,318449115,1304989278,1590942906,1541842707,28782754524,549299388,1310992440,608622738,1828239564,877555110,531720965,12884504,185884668,889798020,146259168,478403004]⟩,⟨[fr229,fr85,fr65,fr27,fr3,fr4,fr5,fr34,fr41,fr146,fr119,fr130,fr240,fr251,fr252,fr61,fr243,fr253],[6,(-164005395),212299408,2901935346,1435693000,28782754524,1205162268,3065454096,1828239564,877555110,(-212299414),30548494,185884668,804425568,146259168,608622738,1632718167,1154315163]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr64,fr146,fr119,fr130,fr251,fr252,fr61,fr243,fr254,fr52],[3,(-511907232),647593655,106149704,758361497,717846500,14391377262,237539738,692606176,438777555,(-106149707),662867902,402212784,73129584,304311369,146259168,92942334,(-914119782)]⟩,⟨[fr229,fr85,fr65,fr2,fr3,fr4,fr5,fr64,fr146,fr119,fr252,fr61,fr243,fr254,fr255,fr53,fr54,fr9],[6,(-468),212299408,30548494,1435693000,28782754524,1011095024,2871386852,877555110,(-212299414),146259168,608622738,197024741,185884668,95493595,(-195012380),609413188,3126551084]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr64,fr46,fr146,fr119,fr130,fr252,fr254,fr255,fr53,fr54,fr51,fr23],[3,(-234),1311194991,106149704,520821759,717846500,14391377262,930145914,304311369,438777555,(-106149707),781637771,73129584,92942334,146259168,(-97506190),304706594,304311369,544831467]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr146,fr119,fr130,fr252,fr61,fr254,fr255,fr53,fr54,fr19],[3,(-234),1632718167,106149704,119540073,717846500,14391377262,930145914,438777555,(-106149707),316564814,73129584,304311369,92942334,146259168,(-97506190),304706594,1331427600]⟩,⟨[fr229,fr85,fr59,fr65,fr27,fr3,fr4,fr34,fr64,fr41,fr146,fr119,fr130,fr252,fr61,fr243,fr254,fr55],[3,(-804425802),647593655,106149704,758361497,717846500,14391377262,237539738,692606176,511906998,438777555,(-106149707),662867902,73129584,304311369,146259168,92942334,402212784]⟩]
private theorem frk14:FQ.allOk 18 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
section
theorem siteE128x0x60 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨3807284291,1098177978,-4153636319,1191136440,885681969,-1718092431,-1189244869,144473643,279588895,0,0,50000000000,20342087,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.bi
  have F:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w (0) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 0 ζ D re F A un yn B t s0 s1 s2
     ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 1 ζ h.q.hv.1 F A un yn B ez t s1 s2 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 2 ζ D F A un ay B ez erz az s0 s1 s3
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 3 ζ D h.q.hv.1 F A un ay B ez erz az t s1
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 4 ζ D F A un yn B ez erz s03 s06 s07
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 0 ζ lev D h.q.hK re F A un yn B ez erz t
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 1 ζ lev D h.q.he.2 re F A un yn B ez erz t
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.bi
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 0 ζ lev I B D re J A un yn F hg hw s1
   ·have s16:1≤e:=by have:=h.q.hi;omega
    exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 1 ζ lev I B D re J A un yn F hg s0 s13
  ·rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 2 ζ lev I B D A un uv yn F hg hw s0 s1
   ·rcases step53 k (3) with s2|s2
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 3 ζ lev I B D J A un yn F hg hw s1 s2
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 4 ζ lev I B D J A un uv yn F hg hw s2
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.q.hc
  have J:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with s0|s0|s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 5 ζ lev F h.q.hv.1 B D J A un ay I hg high.eq la s0
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s3|s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 6 ζ lev F B D A un ay cm high.eq lm s0 s1 s2 s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 7 ζ lev F B D A un ya cm high.w5 lm s0 s1 s2 s3
    ·have s26:1≤e:=by have:=h.q.hi;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 8 ζ lev F B D A un ay cm high.eq high.w2 s0 s1 s2 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 9 ζ lev F B D J A un ay hg high.w2 high.w5 lm la s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 10 ζ lev F B D J A un ay high.w2 lm la s0 s1 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 11 ζ lev F B D J A un ay cm high.w2 high.w5 lm la s11
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 12 ζ lev F B D J A un ay cm high.eq high.w2 high.w5 s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 13 ζ lev F B D J A un ay high.w2 high.w5 lm la s1 s11
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 14 ζ lev F B D J A un ay high.eq lm la s1 s11 s2
    ·have s26:1≤e:=by have:=h.q.hi;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 15 ζ lev F B D A un ay high.w2 high.w5 la s1 s11 s21 s23
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 11 ζ lev F B D J A un ay cm high.w2 high.w5 lm la s11
theorem siteE128x1x60 {P:ℤ} (hp:128≤P):EvenRules53 P ⟨23297190208,18028088836,-19363625779,9355582271,6766611652,-2330668691,-9193523801,-712727192,2248605700,118732911,0,50000000000,10832220,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 5 ζ h.q.hi h.bi h.q.hs h.so A un yn h.q.hc erz t B
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 2 ζ lev h.bi h.q.hs h.so A un yn h.q.hc erz az ar t B
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 3 ζ lev h.q.hi h.bi h.q.hs h.so A un yn h.q.hc erz t B
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with s0|s0
  ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 16 ζ lev F h.bi D h.so A un ue h.q.hc hg hw B s1
   ·have s16:1≤e:=by have:=F;omega
    exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 17 ζ lev F h.bi h.so A un ue ya h.q.hc hg hw B s0 s11
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 18 ζ lev F h.bi D h.so A un uv h.q.hc hg hw B s0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.oddLimit
  have F:=h.q.he.1
  have I:=h.so
  have J:=h.q.hs
  have K:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:128≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases evenDelta53 h.q.hH hb0 with s0|s0|s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 19 ζ lev B h.b0 h.q.hv.1 h.q.he.2 I A un ya h.q.hc hg high.eq la s0
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 20 ζ lev B K A un ya cm ie high.eq high.w5 lm s0 s1 s2
    ·have s26:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 21 ζ lev B K A un ya cm high.eq high.w2 high.w5 s0 s1 s21 s26
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 22 ζ lev B F J I A un ya high.w2 high.w5 lm la s1 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 23 ζ lev B J I A un ya high.w2 high.w5 lm la s0 s1 s11
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 24 ζ lev B F J I A un ya cm high.w2 high.w5 lm la s11
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 25 ζ lev B K I A un uv ya cm ie high.w5 lm s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 22 ζ lev B F J I A un ya high.w2 high.w5 lm la s1 s11
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 26 ζ lev B K I A un ya high.eq high.w2 lm la s1 s11 s2
    ·have s26:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 27 ζ lev B K I A un ya high.w2 high.w5 lm la s1 s11 s23
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 24 ζ lev B F J I A un ya cm high.w2 high.w5 lm la s11
end
section
theorem siteA64x0x60:Rules53 .a 64 ⟨206833299,109817879,-415363707,98924652,108757251,-163301451,-23695308,0,60918365,0,0,5000000000,-93111690,29205283,5060949,0,4867544⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hL
  have F:=h.bi
  have I:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 4 ζ F re h.so A un B h.cz ezr erz kz t l y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 28 ζ lev F re h.so A un B ezr erz kz t l qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 29 ζ lev F h.q.hv.2 h.q.hr h.q.he.1 A un B h.cz D ezr erz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 30 ζ lev F A un B D ez ezr erz kz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 0 ζ lev F h.q.hv.2 A un uv yn B h.cz D ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk6 31 ζ lev I F A ut uv B h.cz D ez kz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 0 ζ lev I F A B D ez ezr erz kz kwz t qz y
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 1 ζ lev I F h.so A uv B h.cz D ez kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hv.2
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ lev J I h.q.hK B K A un uv h.q.hc M D her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 1 ζ lev F J h.q.ha B K A un uv h.q.hc cm M D her y s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ lev F J B K A un uv cm M D her t y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 2 ζ lev F J I h.q.ha B K A uv h.q.hc cm M D her y s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ lev F J B K A un uv cm M D gr her t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ lev F J I B K A uv cm M D gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hi
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=K;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ lev F D Q B I A un uv N J hg hs lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 3 ζ lev F D B I A un uv N J hg hk lmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ lev F D Q B I A un uv N J hg hs t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 4 ζ lev F D B I A un uv N J hg hk t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ lev F D Q B re I A uv N J hs rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 5 ζ lev F D B I A un uv N J hg hk lmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ lev F re I A ut ue cm J hk l y g s0 s1
     ·rcases step53 i 0 with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ lev B re I A ut cm J hk l y g s0 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ lev F B re I A ut cm J hk l y g s0 s2
    ·have s06:1≤e:=by have:=K;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 B s07 s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 w (0) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ lev K F I A un uv cm J hk l y g s1 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ lev F D B I A uv cm J hs l y g s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 ya s01 s2
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ lev F D Q B I A uv cm J hs rv hL lmu g y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 6 ζ lev F D B I A un uv cm J hk lmu g y s0 s1
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 lev g s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 7 ζ lev F D B I A uv ue J hk rv g y s1 s11 s21
     ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 8 ζ lev F B re I A ut ue J hk y s1 s11 s2 s21 s4
       ·have s46:1≤e:=by have:=K;omega
        have s47:=hv s4
        exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 3 B s3 s47
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 9 ζ lev K F B I A un uv J hk y s1 s11 s2 s21 s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 10 ζ lev F B re I A uv ue cm J hk rv y s1 s11 s21
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.cz
  have I:=h.q.hc
  have J:=h.q.hL
  have K:=h.bi
  have M:=h.q.ha
  have N:=h.q.hi
  have Q:=h.q.hp
  have R:=h.so
  have S:=h.b0
  have U:=h.vCases
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 11 ζ lev S D M B A uv I F hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 12 ζ lev S D M B A uv I F J hg high.eq hw la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 13 ζ lev S D M B A uv I F hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 14 ζ lev D M B A uv I F J hg high.eq hw high.w2 la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 15 ζ lev D B re R A uv I F J high.eq hw high.w2 la y h.limit
   ·rcases splitGap53 Q (by decide) (22) with s0|s0
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 16 ζ lev S D B A ut av I F J hg high.eq la y t s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 17 ζ lev S B R A ut I cm F J high.eq la y t s1 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ lev D B R A ut ya I F J hg high.eq la y t s1 s2
     ·have s16:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f7 frk2 0 lev B hg high.eq t s0 s11 s13
    ·rcases U with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 18 ζ lev B R A uv I cm F J high.eq lm la y t s0 s1
     ·have s16:1≤e:=by have:=N;omega
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 19 ζ lev N K D R A uv cm F J high.eq g y t s0 s11
   ·rcases U with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 Q (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 20 ζ lev K D M B A ut cm F high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ lev K D A ut cm F high.w2 high.w5 g y t l s0 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 21 ζ lev N K A ut cm F high.eq g y t l s0 s1 s4 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 22 ζ lev K B A ut cm F high.eq lm g y t l s0 s3 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ lev K A ut ay cm F ie high.eq g y t l s0 s1 s2 s3
      ·rcases splitGap53 Q (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ lev K D B A ut ya cm F high.eq lm y t l s0 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ lev K D B A ut cm F high.w5 g y t l s0 s3
    ·have s06:1≤e:=by have:=N;omega
     rcases splitGap53 Q (by decide) (21) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk3 0 lev D B high.eq high.w2 g s0 s01 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 23 ζ lev N K A un uv cm F high.eq high.w2 g y t l s01 s1
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 24 ζ lev K D B A ut uv cm F J high.w2 lm la g y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 25 ζ lev K D M B A uv cm F J high.eq high.w2 lm la y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 26 ζ lev D B R A uv ue F J hg high.eq hw high.w2 la cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 27 ζ lev D B R A uv ue F J high.eq hw high.w2 la g cg y
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 28 ζ lev D B re R A uv F J hg high.eq hw high.w2 la cg y
theorem siteA64x1x60:Rules53 .a 64 ⟨1464960135,1261061203,-1478220514,513947569,716821815,-483655891,-203898931,-101437123,304706594,0,0,5000000000,-489571002,146259185,30980778,0,24376528⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hc
  have F:=h.q.hi
  have I:=h.q.hL
  have J:=h.bi
  have K:=h.so
  have M:=h.cz
  have N:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,l,x,qz,y⟩|⟨t,y⟩|⟨t,qz,y⟩|⟨t,y⟩|⟨t,x,y⟩|⟨t,qz,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ F J K A ue yn D M ezr erz kwz l y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 29 ζ lev F J K A ue yn D ezr erz kz l qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 30 ζ lev F J h.q.he.1 A ur yn D M I ezr erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk10 31 ζ lev F J K A ue yn D I ezr erz t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ lev F J h.q.he.1 A uv ur yn D M I erz t y B
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with s1|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ lev N K A ut uk D M I ez kwz t y B s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ lev F J K A ut D M I kz t y B s0 s1
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ lev F J K A ya D M I ezr kz kwz t y s01 s06
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ lev F J N A ue D I ez kz t qz y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ lev F N K A uv D M I ez kz kwz t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.hi
  have F:=h.q.hL
  have I:=h.q.he.2
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.b0
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨t,y⟩|⟨t,j,y⟩|⟨t,l,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ lev D h.bi h.q.hK I N A un uv M J F her y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ lev D Q h.q.ha N A uv ya M cm J F her t y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ lev D Q I N A un uv M J F her t y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ lev D Q h.q.ha N A uv ya M cm J F her j y B s0
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ lev D Q I N A un uv cm J her t l y B s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ lev D Q K h.q.ha N A uv ya cm J her t l y B s0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ lev D h.bi K I A uv cm J F hw gr her t y B
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  have F:=h.q.hi
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=F;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 0 ζ lev F I Q D J A uv ue ya N K hg hs lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ lev F I D J A uv N K hg hk rv lmu t y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ lev F I Q D J A uv ue ya N K hg hs t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 3 ζ lev F I D J A uv N K hg hk rv t l y B s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ lev F I Q D J A uv ue ya N K hs rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ lev I h.q.hv.2 D J A un uv N K hg hk lmu t y B s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ lev F I re J A ue cm K hk rv l y g B s0
    ·have s06:1≤e:=by have:=F;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ lev F I D J A ue ya cm K hk rv l y g s01 s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ lev F I Q D J A uv ue ya N K hs rv lmu g y s0
   ·rcases nearDiv53 nuq with s1|⟨s1,s11⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 7 ζ lev I D J A un uv cm K hk rv lmu g y B s0 s1
    ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 lev g s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 8 ζ lev F I D J A uv ue K hk rv g y B s0 s1 s21
     ·rcases splitGap53 h.q.hp (by decide) (0) with s3|s3
      ·rcases h.vCases with s4|⟨s4,s41,s42,s43,s44,s45⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ lev I re J A un ue K hk y B s0 s1 s11 s2 s21 s4
       ·have s46:1≤e:=by have:=F;omega
        have s47:=hv s4
        exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 10 ζ lev F I D J A ue ya K hk rv y s1 s11 s2 s21 s41 s47
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 11 ζ lev F I D J A uv K hk rv y B s1 s11 s2 s21 s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 12 ζ lev F I D J A uv ue cm K hk rv y B s0 s1 s21
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.cz
  have I:=h.q.hL
  have J:=h.q.hc
  have K:=h.b0
  have M:=h.oddLimit
  have N:=h.so
  have Q:=h.bi
  have R:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high
  have hw:r+1≤w:=high.hw
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g|⟨g,cg⟩|⟨g,cg⟩|⟨g,cg⟩
  ·specialize one g
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y⟩|⟨t,y⟩|⟨t,l,x,y⟩|⟨t,x,y⟩|⟨t,l,y,_⟩|⟨t,y⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ lev D K B A uv ue ya J F hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ lev K B N A ut uv ya J F I hg high.eq lm la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 18 ζ lev K B N A ut uv ya J F hg high.eq lm la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 19 ζ lev D K B A uv ue ya J F I hg high.eq high.w2 lm la y
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 20 ζ lev D K B A uv ue ya J F high.eq high.w2 lm la y l M
   ·rcases splitGap53 R (by decide) (22) with s0|s0
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases splitGap53 R (by decide) (21) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ lev K h.q.hv.1 h.q.ha B N A ut ya J F I hg high.eq y t s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 22 ζ lev D K A ut ya J F I hg high.eq la y t s1 s2 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 23 ζ lev K h.q.hv.1 B N A ut ya J F I hg high.eq la y t s2
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 24 ζ lev K B N A ut ya J F I hg high.eq la y t s11 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 25 ζ lev D K N A ut uv ya J cm F I high.eq high.w2 la y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases splitGap53 R (by decide) (20) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 26 ζ lev Q h.q.ha B A av ya cm F high.w2 high.w5 lm g y t l s1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s2|s2
      ·rcases step53 i 0 with s3|s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·rcases splitGap53 R (by decide) (21) with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 27 ζ lev Q h.q.ha A ut ya cm F high.w2 high.w5 lm g y t l s5 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 28 ζ lev D Q A ut cm F high.w2 high.w5 g y t l s2 s5 s6
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 29 ζ lev D Q A ut cm F high.eq g y t l s0 s1 s2 s4 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 30 ζ lev D Q B A ut cm F high.eq lm g y t l s0 s2 s4
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 31 ζ lev Q B A ut cm F high.w2 high.w5 g y t l s1 s2 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ lev D Q B A ut ya cm F high.eq lm g y t l s0 s2
    ·have s06:1≤e:=by have:=D;omega
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ lev D Q B A ut ya cm F high.w2 high.w5 g y t l s0 s01
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ lev D B A ut uv ya cm F I high.w2 high.w5 lm la g y7 eq7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ lev D K B A uv av ya cm F I high.w2 high.w5 lm la y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ lev D K B N A uv ue F I high.eq high.w2 la g cg y M
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ lev D K B A uv ue F I high.eq high.w2 lm la g cg y M
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ lev D K B N A uv ue cm F I high.eq high.w2 la cg y M
end
section
theorem siteE64x0x60:EvenRules53 64 ⟨483223508,166051726,-462289094,139969942,103175996,-108719589,-138795598,19867225,33361410,0,0,5000000000,767165,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hc
  have D:=h.q.hv.2
  have F:=h.bi
  have I:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
   ·rcases step53 e 0 with s1|s1
    ·rcases step53 w (0) with s2|s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 6 ζ F re I A yn B ezr erz s0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 7 ζ F h.q.hv.1 I A ut yn B ez t s1 s2
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 8 ζ F h.q.hv.1 I A ut yn B ez erz t s1
   ·obtain ⟨s06,s07,s08,_⟩:=hz.hv s0
    exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 9 ζ F D I A yn B ez ezr erz s03 s07
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 5 ζ lev F D re I A ut yn ay B erz az t
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 6 ζ lev F D re I A yn B ez ezr erz t
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hc
  have F:=h.q.hv.2
  have I:=h.bi
  have J:=h.so
  have K:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (0) with s1|s1
   ·rcases step53 w (-1) with s2|s2
    ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (-1) with s3|s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 2 ζ lev I F B re J A un uv yn D hg s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 3 ζ lev K I A un uv ue yn D hg ie s2 s3
    ·rcases h.vCases with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 4 ζ lev I B re J A ut yn D hg s0 s1 s3
     ·have s36:1≤e:=by have:=K;omega
      rcases splitGap53 h.q.hp (by decide) (0) with s4|s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 B s0 s2 s33 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 5 ζ lev I F B J A un uv yn D hg s0 s4
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases step53 w (1) with s3|s3
     ·rcases step53 i 0 with s4|s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 6 ζ lev I B re J A ut yn D hg s0 s1 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 7 ζ lev I B re J A ut yn D hg s2 s3 s4
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 8 ζ lev I F B re J A ut yn D hg s0 s3
    ·have s26:1≤e:=by have:=K;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 9 ζ lev I F B J A ut yn D hg s0 s1 s23
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 10 ζ lev K I F B J A ue yn D hg hw s0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hv.2
  have D:=h.q.he.2
  have F:=h.bi
  have I:=h.q.hc
  have J:=h.so
  have K:=h.q.hi
  have M:=h.vCases
  have N:=h.q.hH
  have Q:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=N;omega) (2) with s0|s0
  ·rcases splitGap53 Q (by decide) (25) with s1|s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 11 ζ lev F h.q.hv.1 B D A ut yn I hg high.eq la s0 s1
   ·rcases h.bucket hg with s2|⟨s2,s21⟩|⟨s2,s21⟩|⟨s2,s21⟩
    ·rcases M with s3|⟨s3,s31,s32,s33,s34,s35⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 12 ζ lev F B D J A uv ay I high.w5 la s0 s1 s3
     ·have s36:1≤e:=by have:=K;omega
      rcases splitMultiple53 hb0 (by have:=N;omega) (1) with s4|s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 13 ζ lev F B A uv ay I high.w2 high.w5 la h.limit s1 s31 s4
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 14 ζ lev K F B A uv ay cm ie high.eq s1 s2 s31 s4
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 7 ζ F B D J A uv ay I high.w2 high.w5 la s1 s21
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 15 ζ lev F B D J A uv ay high.w2 high.w5 la s0 s1 s21
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 16 ζ lev F B D J A uv ay high.w2 high.w5 la s0 s1 s21
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases M with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·rcases splitGap53 Q (by decide) (21) with s3|s3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s4|s4
      ·rcases splitGap53 Q (by decide) (20) with s5|s5
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 17 ζ lev F B h.q.ha D A ut yn cm high.w5 lm s0 s1 s5
       ·rcases step53 e 0 with s6|s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 18 ζ lev F A ut yn cm ie high.w2 high.w5 s0 s1 s3 s6
        ·rcases step53 i 0 with s7|s7
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 19 ζ lev F D A ut yn cm high.eq lm s0 s1 s2 s3 s7
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 20 ζ lev F A ut ay cm high.eq s0 s1 s2 s4 s5 s6 s7
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 21 ζ lev F B D A ut ya I high.w5 lm s0 s2 s3 s4
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s4|s4
      ·rcases step53 e 0 with s5|s5
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 22 ζ lev F A ut ay cm ie high.eq high.w5 s0 s1 s2 s3 s5
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 23 ζ lev F A ut ay cm high.eq high.w5 s0 s1 s2 s3 s4 s5
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 24 ζ lev F B A ut ya cm ie high.w5 lm s0 s1 s2 s4
    ·have s26:1≤e:=by have:=K;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 25 ζ lev F B D A ut ay cm high.eq high.w2 s0 s1 s2 s21
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 26 ζ lev F B D J A uv ay high.w2 high.w5 lm la s0 s11
   ·rcases splitMultiple53 hb0 (by have:=N;omega) (8) with s2|s2
    ·rcases splitGap53 Q (by decide) (63) with s3|s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 27 ζ lev F B D A ut yn high.eq high.w2 lm la s1 s11 s3
     ·rcases M with s4|⟨s4,s41,s42,s43,s44,s45⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
       ·rcases step53 e 0 with s6|s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 8 ζ F J A ut yn ay ie high.eq high.w2 lm s11 s3 s6
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 28 ζ lev K F J A ut ay cm high.eq s1 s3 s4 s5 s6
       ·rcases step53 a (2) with s6|s6
        ·rcases step53 i 0 with s7|s7
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 9 ζ F D J A ut ya high.eq lm s11 s3 s4 s5 s7
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 29 ζ lev F J A ut cm ie high.eq s1 s3 s4 s5 s6 s7
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 30 ζ lev F B D J A ut high.eq s1 s11 s2 s4 s5 s6
      ·have s46:1≤e:=by have:=K;omega
       rcases splitMultiple53 hb0 (by have:=N;omega) (7) with s5|s5
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk7 31 ζ lev F B D A uv ay high.w2 high.w5 la s11 s3 s41 s5
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ lev F D A ut ay cm high.eq high.w2 s1 s4 s41 s43 s5
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ lev F B D J A uv ay cm high.w2 high.w5 lm la s2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ lev F B D J A uv ay cm high.w2 high.w5 lm la s11
theorem siteE64x1x60:EvenRules53 64 ⟨1005517523,676406247,-717060416,356120739,240905212,-95763555,-339661358,-22444583,82296805,0,0,5000000000,20,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change k-r+w=0∨H≤2*(k-r+w)∨2*(k-r+w)≤ -H at cost
  rcases cost with t|t|t
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk4 10 ζ h.q.hi h.bi h.q.hs h.so A un yn h.q.hc erz t B
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 10 ζ lev h.q.hi h.bi h.q.hs h.so A un h.q.hc erz az ar t B
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk5 11 ζ lev h.q.hi h.bi h.q.hs h.so A un yn h.q.hc erz t B
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (0) with s0|s0
  ·rcases step53 w (0) with s1|s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ lev h.q.hi h.bi h.so A un ue h.q.hc hg hw B s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 4 ζ lev h.q.hi h.bi h.q.hv.1 D h.so A un h.q.hc hg B s0 s1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 5 ζ lev h.q.hi h.bi D h.so A un uv h.q.hc hg hw B s0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.he.1
  have F:=h.so
  have I:=h.bi
  have J:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have hw:r+1≤w:=high.hw
  rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (2) with s0|s0
  ·rcases splitGap53 h.q.hp (by decide) (25) with s1|s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 6 ζ lev h.b0 J h.q.he.2 F A un ya h.q.hc hg high.eq la s0 s1
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 7 ζ lev B I J D F A un ya h.q.hc hg high.eq s0 s1
  ·rcases h.bucket hg with s1|⟨s1,s11⟩|⟨s1,s11⟩|⟨s1,s11⟩
   ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 8 ζ lev B I A un ya cm ie high.eq high.w5 lm s0 s1 s2
    ·have s26:1≤e:=by have:=B;omega
     exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 9 ζ lev B I A un ya cm high.eq high.w2 high.w5 s0 s1 s21 s26
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 10 ζ lev B I D F A un ya high.w2 high.w5 lm la s0 s11
   ·rcases splitMultiple53 hb0 (by have:=h.q.hH;omega) (8) with s2|s2
    ·rcases splitGap53 h.q.hp (by decide) (63) with s3|s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 11 ζ lev B I F A un ya high.w2 high.w5 lm la s1 s11 s3
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 12 ζ lev B I J F A un ya high.eq lm la s11 s2 s3
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 13 ζ lev B I D F A un ya cm high.w2 high.w5 lm la s2
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 14 ζ lev B I D F A un ya cm high.w2 high.w5 lm la s11
