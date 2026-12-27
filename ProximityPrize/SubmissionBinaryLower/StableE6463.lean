import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsStableE6463
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 113790800 (.sub (.v 0) (.v 1))) (.mul 6885905 (.v 1))) (.mul (-101354266) (.v 2))) (.mul 47186337 (.v 3))) (.mul 35590650 (.sub (.v 4) (.v 5)))) (.mul (-82776387) (.v 6))) (.mul (-47007739) (.sub (.v 7) (.v 5)))) (.mul 7974662 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 10863401 (.v 11))) (.mul 150000500 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr17:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr18:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr20:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr21:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr22:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr24:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr25:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr26:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr27:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr28:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr32:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr33:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr34:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr35:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr36:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr37:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr38:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr39:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr40:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr41:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr42:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr43:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr44:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr45:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr47:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 113790800 (.sub (.v 0) (.v 1))) (.mul 6885905 (.v 1))) (.mul (-101354266) (.v 2))) (.mul 47186337 (.v 3))) (.mul 35590650 (.sub (.v 4) (.v 5)))) (.mul (-82776387) (.v 6))) (.mul (-47007739) (.sub (.v 7) (.v 5)))) (.mul 7974662 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 10863401 (.v 11))) (.mul 71238824 (.v 6))) (.mul 150000500 (.v 10))) (.mul 251137 (.v 12))) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr49:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 1)))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr52:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr53:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr54:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr55:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr56:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr57:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr58:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr59:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr60:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr61:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr62:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 0))
private noncomputable def fr64:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr65:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr66:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr67:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 0))
private noncomputable def fr69:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def fr70:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def fr71:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr72:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr73:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr74:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr75:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 11)
private noncomputable def fr76:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr77:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr78:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr80:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr81:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr82:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def fr83:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr84:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr85:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr86:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def fr88:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr89:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr90:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr92:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def fr93:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr94:FQ.R:=.eq (.v 12) (.mul 2 (.k 64))
private noncomputable def fr95:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr96:FQ.R:=.eq (.v 12) (.mul 3 (.k 64))
private noncomputable def fr97:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def fr99:FQ.R:=.le (.v 4) (.k 51)
private noncomputable def fr100:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.add (.k 51) (.k 1)) (.v 0)
private noncomputable def fr102:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 25))
private noncomputable def fr103:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr104:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr105:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr106:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr107:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr108:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def fr109:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def fr110:FQ.R:=.le (.mul 4 (.k 64)) (.v 7)
private noncomputable def fr111:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr113:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr115:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr116:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr117:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def fr118:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def fr119:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr120:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 7))
private noncomputable def fr122:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr123:FQ.R:=.le (.mul 64 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr124:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr125:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def fr126:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 3)
private noncomputable def fr127:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr129:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr130:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def fr131:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr132:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr133:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def fr135:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr136:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr137:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr138:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr139:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr140:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr141:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def fr142:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr143:FQ.R:=.le (.v 3) (.k 43)
private noncomputable def fr144:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr145:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr147:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def fr148:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr149:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr150:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 6)
private noncomputable def fr151:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 3)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr153:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr154:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr155:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 3)
private noncomputable def fr156:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 0)
private noncomputable def fr157:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr160:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr161:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr163:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr164:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr165:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr166:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr167:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr168:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr169:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr170:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr171:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr172:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr173:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr174:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr175:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr176:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr177:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr179:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def fr180:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def fr181:FQ.R:=.le (.v 7) (.k 257)
private noncomputable def fr182:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def fr183:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fr184:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def fr185:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fr186:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2353081449 (.sub (.v 0) (.v 1))) (.mul 1076425475 (.v 1))) (.mul (-1210371682) (.v 2))) (.mul 564016062 (.v 3))) (.mul 424499012 (.sub (.v 4) (.v 5)))) (.mul (-988514474) (.v 6))) (.mul (-567149259) (.sub (.v 7) (.v 5)))) (.mul 95233252 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 145784044 (.v 11))) (.mul 150000500 (.v 10))) (.k 0)
private noncomputable def fr189:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr190:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr192:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2353081449 (.sub (.v 0) (.v 1))) (.mul 1076425475 (.v 1))) (.mul (-1210371682) (.v 2))) (.mul 564016062 (.v 3))) (.mul 424499012 (.sub (.v 4) (.v 5)))) (.mul (-988514474) (.v 6))) (.mul (-567149259) (.sub (.v 7) (.v 5)))) (.mul 95233252 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 145784044 (.v 11))) (.mul 540642560 (.v 6))) (.mul 150000500 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr193:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr194:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr195:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr196:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr198:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr199:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr200:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr201:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr202:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr203:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr204:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def fr205:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr206:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr207:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr208:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr209:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr210:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr211:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr212:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr213:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr214:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr215:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr216:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def fr217:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr218:FQ.R:=.le (.v 8) (.k 189)
private noncomputable def fr219:FQ.R:=.le (.v 5) (.k 85)
private noncomputable def fr220:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 21))
private noncomputable def fr221:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr222:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr223:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr224:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr225:FQ.R:=.le (.v 9) (.k 151)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 1))
private noncomputable def fr227:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr228:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr229:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr230:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def fr231:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr232:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def fr233:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 13)
private noncomputable def fr234:FQ.R:=.le (.v 13) (.k 404)
private noncomputable def fr235:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr236:FQ.R:=.le (.v 7) (.k 256)
private noncomputable def fr237:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 7)
private noncomputable def fr238:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr239:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr25,fr26,fr27],[1,1,1]⟩,⟨[fr72,fr73,fr74],[1,2,1]⟩,⟨[fr100,fr101,fr102],[1,1,1]⟩,⟨[fr127,fr128,fr129],[1,1,1]⟩,⟨[fr100,fr185,fr186],[1,1,1]⟩,⟨[fr100,fr156,fr220],[1,1,1]⟩]
private theorem frk0:FQ.allOk 2 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr36,fr155,fr156,fr157,fr158],[2,2,2,2,1]⟩,⟨[fr80,fr3,fr163,fr59,fr62],[3,2,1,1,2]⟩,⟨[fr80,fr3,fr59,fr163,fr62],[3,2,1,1,2]⟩]
private theorem frk1:FQ.allOk 4 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr36,fr37,fr38,fr39,fr40],[1,2,2,1,1]⟩,⟨[fr51,fr81,fr195,fr59,fr196],[2,2,2,2,1]⟩,⟨[fr51,fr81,fr195,fr198,fr196],[2,2,2,2,1]⟩,⟨[fr81,fr195,fr198,fr166,fr196],[2,2,2,(-2),1]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr51,fr52,fr53,fr54,fr55,fr56,fr57],[12,2,12,12,10,22,7]⟩,⟨[fr80,fr51,fr81,fr82,fr83,fr84,fr85],[5,3,3,4,1,3,6]⟩,⟨[fr80,fr51,fr81,fr13,fr82,fr83,fr111],[5,3,3,3,4,1,6]⟩,⟨[fr80,fr51,fr81,fr13,fr83,fr117,fr118],[5,3,3,3,1,(-4),6]⟩,⟨[fr80,fr19,fr164,fr165,fr166,fr167],[2,1,1,1,(-3),1]⟩,⟨[fr169,fr164,fr172,fr166,fr167],[1,1,1,(-5),1]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr55,fr2,fr28,fr51,fr67,fr68,fr69,fr70],[2,7,3,1,1,1,3,2]⟩,⟨[fr80,fr137,fr138,fr139,fr26,fr140,fr141,fr85],[13,2,6,3,3,6,4,6]⟩,⟨[fr51,fr81,fr144,fr145,fr141,fr146,fr147,fr148],[4,6,2,2,8,2,10,5]⟩,⟨[fr80,fr51,fr81,fr175,fr176,fr177,fr178,fr85],[5,3,3,3,4,1,3,6]⟩,⟨[fr51,fr81,fr54,fr144,fr148,fr141,fr146,fr179],[10,4,6,2,5,8,2,10]⟩,⟨[fr51,fr81,fr169,fr137,fr138,fr182,fr183,fr184],[3,2,1,1,3,2,3,3]⟩,⟨[fr80,fr137,fr138,fr26,fr141,fr139,fr147,fr140],[7,2,6,3,4,3,6,6]⟩,⟨[fr51,fr175,fr176,fr169,fr177,fr228,fr229,fr230],[3,3,4,3,1,2,3,8]⟩,⟨[fr51,fr81,fr54,fr144,fr148,fr141,fr232,fr179],[10,6,4,2,5,8,2,10]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr2,fr28,fr12,fr51,fr105,fr106,fr107,fr108,fr109],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr28,fr12,fr51,fr105,fr106,fr107,fr108,fr110],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr51,fr168,fr169,fr170,fr171,fr172,fr173],[3,1,3,1,2,2,1]⟩,⟨[fr209,fr210,fr211,fr26,fr148,fr212,fr145,fr213],[7,2,6,3,3,4,3,6]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr55,fr19,fr2,fr51,fr67,fr130,fr131,fr132,fr133,fr134],[4,1,2,1,1,4,(-2),2,1,1]⟩,⟨[fr55,fr2,fr51,fr67,fr130,fr131,fr142,fr132,fr143,fr134],[7,5,2,2,4,(-2),1,2,2,1]⟩,⟨[fr55,fr19,fr51,fr67,fr149,fr132,fr150,fr151,fr152,fr134],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[fr209,fr214,fr211,fr26,fr215,fr216,fr217,fr143,fr218,fr219],[42,22,(-11),21,1,1,40,9,2,32]⟩,⟨[fr51,fr221,fr54,fr227,fr222,fr148,fr223,fr146,fr213,fr226],[3,1,3,1,4,2,4,2,4,1]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr221,fr222,fr26,fr148,fr223,fr145,fr224,fr217,fr146,fr225,fr226],[166,126,84,23,252,4,4,114,172,8,166]⟩]
private theorem frk7:FQ.allOk 10 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[3,32590203,367214866,233405914,87308771,92518303,23923986,174615742,53057504,20655915,33058531,497849472]⟩,⟨[fr0,fr1,fr12,fr2,fr13,fr4,fr14,fr15,fr16,fr7,fr10,fr17,fr18],[2,21726802,248294996,1066378398,222874260,213809790,327367413,4532235,15949324,413847770,(-151692960),15949324,468990542]⟩,⟨[fr0,fr1,fr19,fr3,fr14,fr20,fr5,fr6,fr8,fr10,fr21,fr22],[1,10863401,6885905,106904895,165949824,32099254,96822031,7974662,50677133,47007739,94193476,94194076]⟩,⟨[fr0,fr1,fr2,fr3,fr14,fr15,fr16,fr7,fr9,fr10,fr17,fr23,fr24],[2,21726802,52506534,213809790,327367413,4532235,98725860,75890482,89662292,(-193098534),98725860,174617542,82776536]⟩,⟨[fr0,fr1,fr2,fr28,fr3,fr4,fr14,fr15,fr16,fr10,fr17,fr29,fr30],[6,65180406,385191942,303562226,468990542,172438828,982102239,13596705,47847972,13911662,47847972,297026084,199632238]⟩,⟨[fr0,fr1,fr2,fr3,fr14,fr15,fr16,fr7,fr9,fr10,fr17,fr31,fr32],[2,21726802,314432847,213809790,327367413,4532235,11417089,163199253,176971063,(-105789763),11417089,4532235,174617542]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr14,fr15,fr16,fr7,fr10,fr33,fr34,fr35],[2,21726802,321493410,124147498,89662292,327367413,4532235,15949324,165552774,169908062,181504200,98726762,96548048]⟩,⟨[fr0,fr1,fr41,fr3,fr14,fr15,fr16,fr7,fr9,fr42,fr10,fr43,fr30],[6,65180406,45921010,641429370,982102239,13596705,47847972,238962208,184581694,47847972,1768796,284886818,27193410]⟩,⟨[fr0,fr1,fr12,fr2,fr28,fr3,fr5,fr15,fr6,fr16,fr9,fr42,fr44],[2,21726802,1200,303015758,174616342,213809790,654734826,331899648,4532235,11417089,165553974,11417089,47186337]⟩,⟨[fr0,fr1,fr41,fr2,fr3,fr4,fr5,fr15,fr6,fr7,fr45,fr46],[3,32590203,20655915,300386752,226520609,94194076,982102239,497849472,23923986,227673246,59942809,53385975]⟩,⟨[fr188,fr1,fr2,fr3,fr4,fr6,fr16,fr7,fr8,fr9,fr42,fr10,fr11],[12,1749408528,9637817960,15100909904,218961784,252929663,889869361,437916368,286897542,11137359778,889869361,(-6330269176),4085604048]⟩,⟨[fr188,fr1,fr19,fr2,fr3,fr14,fr189,fr5,fr6,fr8,fr10,fr190],[1,145784044,1076424875,766657266,1276655974,340467004,300,1929212691,95233552,988514474,(-564016062),1131165321]⟩,⟨[fr188,fr1,fr12,fr2,fr13,fr4,fr14,fr15,fr16,fr7,fr17,fr191,fr24],[2,291568088,976743998,10746277374,848998024,2553311948,633117751,47816257,3978591772,2953772946,3978591772,9376196974,3788125268]⟩,⟨[fr188,fr1,fr2,fr51,fr3,fr4,fr14,fr15,fr16,fr9,fr10,fr17,fr31],[10,1457840440,8807784236,308504222,12789761068,285302894,3165588755,239081285,570599788,9885144740,(-5640154620),570599788,381732732]⟩,⟨[fr188,fr1,fr2,fr3,fr4,fr14,fr15,fr16,fr7,fr10,fr33,fr34,fr35],[2,291568088,7816045380,488371999,2064939949,633117751,47816257,190466504,1977028948,3009570487,4130678422,2160572463,4122955709]⟩,⟨[fr188,fr1,fr41,fr19,fr2,fr3,fr4,fr14,fr15,fr16,fr9,fr42,fr30],[2,291568088,1128030924,454536370,214019780,1989295886,564016062,633117751,47816257,190466504,189349448,190466504,659648576]⟩,⟨[fr188,fr1,fr2,fr28,fr3,fr5,fr15,fr6,fr16,fr9,fr42,fr58,fr44],[2,291568088,1642794224,109479692,2553311948,1266235502,680934008,47816257,142650247,1977028948,142650247,1200,564016062]⟩,⟨[fr188,fr1,fr41,fr2,fr51,fr3,fr4,fr5,fr15,fr6,fr45,fr46],[1,145784044,988514474,297848746,87910401,987511268,377055107,633117751,340467004,95233252,234404860,212249506]⟩]
private theorem frk8:FQ.allOk 12 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr47,fr1,fr41,fr2,fr28,fr48,fr3,fr4,fr5,fr15,fr6,fr49,fr50],[1,10863401,11537563,20205172,75891082,59942809,95487806,11417089,327367413,165949824,7974662,251137,17795325]⟩,⟨[fr47,fr1,fr19,fr4,fr20,fr5,fr15,fr6,fr49,fr58,fr22,fr59,fr26],[1,10863401,20873757,22954652,11537563,327367413,165949824,7974662,251137,24053087,1277033,9535658,83950243]⟩,⟨[fr47,fr1,fr3,fr20,fr5,fr15,fr6,fr49,fr60,fr61,fr22,fr59,fr62],[1,10863401,137843887,35590650,327367413,165949824,7974662,251137,24053087,47007739,47186337,77301179,30938992]⟩,⟨[fr47,fr1,fr41,fr28,fr3,fr4,fr14,fr6,fr49,fr63,fr64,fr65,fr66],[6,65180406,69225378,335460874,453041218,188388152,995698944,47847972,1506822,46829141,(-480887886),119885618,27193410]⟩,⟨[fr47,fr1,fr2,fr28,fr3,fr4,fr5,fr15,fr6,fr49,fr60,fr63,fr30],[6,65180406,480887886,284800634,453041218,188388152,1964204478,995698944,47847972,1506822,50660240,46829141,119885618]⟩,⟨[fr47,fr1,fr41,fr2,fr28,fr3,fr4,fr5,fr15,fr6,fr49,fr58,fr71],[2,21726802,23075126,40410344,151782164,190975612,22834178,654734826,331899648,15949324,502274,119885618,24352159]⟩,⟨[fr47,fr2,fr28,fr3,fr4,fr5,fr6,fr75,fr49,fr60,fr76,fr77,fr78,fr79],[12,753857403,785020345,926684241,210061545,3928408956,95695944,130360812,43466528,52616162,118010441,73056477,280974846,1991397888]⟩,⟨[fr47,fr1,fr41,fr2,fr28,fr3,fr4,fr55,fr16,fr49,fr78,fr11,fr86,fr87],[10,108634010,115375630,1041251046,639025202,715106824,353942126,45322350,79746620,242282606,(-119885618),1659498240,199632238,118010441]⟩,⟨[fr47,fr1,fr28,fr3,fr88,fr16,fr60,fr78,fr89,fr11,fr90,fr91,fr92,fr93],[10,108634010,346071886,1069048950,220207570,79746620,447263204,79746620,172438828,1659498240,174885220,217761178,846737182,235931685]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr55,fr16,fr76,fr78,fr11,fr86,fr94,fr95],[12,20440315,753857403,837636507,999740718,283118022,54386820,95695944,118010441,280974846,1991397888,168752421,(-43466528),(-130360812)]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr55,fr16,fr76,fr78,fr11,fr86,fr96,fr97],[12,20440315,753857403,837636507,999740718,283118022,54386820,95695944,118010441,280974846,1991397888,168752421,(-12924),43453604]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr55,fr16,fr75,fr76,fr78,fr11,fr86,fr98],[12,20440315,753857403,837636507,999740718,283118022,54386820,95695944,86894284,118010441,280974846,1991397888,168752421,43466528]⟩,⟨[fr47,fr2,fr28,fr3,fr14,fr15,fr6,fr75,fr49,fr60,fr77,fr78,fr87,fr99],[2,348684114,103497392,25421638,327367413,4532235,15949324,21726802,210617228,71118950,94194076,(-94194076),47007739,117028254]⟩,⟨[fr47,fr1,fr2,fr28,fr3,fr4,fr14,fr15,fr16,fr60,fr78,fr87,fr92,fr103],[6,65180406,385191942,173155366,468990542,172438828,982102239,13596705,47847972,130406860,47847972,30879817,94189122,199632238]⟩,⟨[fr47,fr2,fr28,fr4,fr14,fr15,fr6,fr60,fr77,fr104,fr78,fr87,fr94,fr95],[6,2053281522,737841852,259478146,982102239,13596705,47847972,121750234,190975612,595221206,(-190975612),308894747,(-448638452),(-65180406)]⟩,⟨[fr47,fr1,fr41,fr3,fr14,fr15,fr6,fr78,fr112,fr113,fr93,fr92,fr114,fr59],[2,21726802,25251589,213809790,327367413,4532235,15949324,94194076,87308171,6885905,47186337,187885878,71359898,195822627]⟩,⟨[fr47,fr1,fr41,fr28,fr3,fr14,fr6,fr78,fr115,fr93,fr92,fr64,fr116,fr66],[6,65180406,69225378,312626696,641429370,995698944,47847972,211222330,353942126,141559011,420937838,(-1120269604),211222330,27193410]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr14,fr15,fr6,fr77,fr78,fr112,fr94,fr95],[6,91702360,199913040,241802592,404336900,46025552,982102239,13596705,47847972,95533459,22476982,118010441,(-21733264),(-65180406)]⟩,⟨[fr47,fr2,fr3,fr14,fr15,fr6,fr60,fr76,fr77,fr115,fr96,fr97,fr119,fr120],[6,1043909166,358311348,982102239,13596705,47847972,523849026,47186337,141559011,140487423,(-233705774),21726802,404329056,754878024]⟩,⟨[fr47,fr2,fr28,fr3,fr4,fr14,fr15,fr6,fr60,fr77,fr78,fr96,fr97,fr121],[30,3123753138,1903545642,1785663618,702169524,4910511195,67983525,239239860,13529964,359656854,(-359656854),(-944115838),108634010,354031323]⟩,⟨[fr47,fr41,fr28,fr3,fr14,fr15,fr16,fr78,fr115,fr96,fr97,fr24,fr122,fr123],[30,346126890,442863876,3207146850,4910511195,67983525,2176381254,2176381254,649441026,4127960378,108634010,1937141394,3360808812,707795055]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr14,fr15,fr124,fr78,fr96,fr97,fr31,fr125],[6,69225378,2324100978,949865238,145839036,495590334,982102239,13596705,213543900,(-213543900),(-472048226),21726802,261391872,708062646]⟩,⟨[fr47,fr41,fr3,fr14,fr15,fr124,fr78,fr112,fr113,fr96,fr97,fr31,fr126,fr59],[6,172449011,641429370,982102239,13596705,48347122,116849656,144539063,20657715,188738886,21726802,96195094,283118022,587467881]⟩,⟨[fr47,fr2,fr28,fr3,fr4,fr14,fr15,fr6,fr75,fr77,fr78,fr112,fr113,fr98],[18,874846200,908812496,1213010700,138076656,2946306717,40790115,143543916,130341426,286600377,67430946,262328963,91702360,65199792]⟩,⟨[fr47,fr41,fr19,fr135,fr14,fr15,fr6,fr75,fr49,fr78,fr59,fr26,fr136,fr93],[2,23075126,227581600,165553974,327367413,4532235,15949324,21726802,353337024,(-165553974),202708532,213809790,353942126,47186337]⟩,⟨[fr47,fr1,fr19,fr14,fr15,fr16,fr78,fr153,fr59,fr26,fr92,fr91,fr154,fr93],[2,21726802,448159600,327367413,4532235,188388152,188388152,110289000,312997532,213809790,376274030,353942126,172438828,47186337]⟩,⟨[fr47,fr1,fr14,fr15,fr124,fr78,fr89,fr153,fr59,fr26,fr92,fr159,fr160,fr93],[58,630077258,9493654977,131434815,1259137592,(-1259137592),1344478800,61263800,5939811228,6200483910,2845074070,1721667988,1835987546,1368403773]⟩,⟨[fr47,fr1,fr41,fr19,fr2,fr4,fr14,fr15,fr16,fr49,fr78,fr161,fr26,fr87],[2,21726802,422339602,55142772,359930302,190567768,327367413,4532235,15949324,367868102,(-183682914),199632238,23242022,143381431]⟩,⟨[fr47,fr1,fr19,fr14,fr15,fr16,fr78,fr89,fr153,fr59,fr26,fr92,fr162,fr93],[30,325902030,1721667988,4910511195,67983525,239239860,239239860,517316484,447263204,3487891184,3207146850,2540211546,653283534,707795055]⟩,⟨[fr47,fr19,fr4,fr14,fr15,fr6,fr76,fr77,fr78,fr153,fr59,fr26,fr94,fr95],[36,372375526,630184635,5892613434,81580230,287087832,354031323,219169431,842924538,52616162,303953474,2780052723,(-130399584),(-391082436)]⟩,⟨[fr47,fr19,fr4,fr14,fr15,fr6,fr76,fr77,fr78,fr153,fr59,fr26,fr96,fr97],[36,372375526,630184635,5892613434,81580230,287087832,354031323,219169431,842924538,52616162,303953474,2780052723,(-38772),130360812]⟩,⟨[fr47,fr19,fr4,fr14,fr15,fr6,fr75,fr76,fr77,fr78,fr153,fr59,fr26,fr98],[36,372375526,630184635,5892613434,81580230,287087832,260682852,354031323,219169431,842924538,52616162,303953474,2780052723,130399584]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr47,fr2,fr28,fr4,fr14,fr15,fr16,fr75,fr49,fr60,fr104,fr78,fr174,fr87],[2,1066378398,214048636,213809790,327367413,4532235,15949324,21726802,436078948,199799134,23242022,(-206924936),222874260,166623453]⟩,⟨[fr47,fr1,fr28,fr3,fr14,fr15,fr16,fr60,fr78,fr89,fr92,fr91,fr180,fr59],[10,108634010,157326538,1069048950,1636837065,22661175,79746620,164145182,79746620,78066154,469246486,123388504,471863370,692070940]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr14,fr15,fr124,fr76,fr78,fr31,fr94,fr95],[12,20440315,753857403,837636507,999740718,283118022,1964204478,27193410,73056477,118010441,280974846,168752421,(-43466528),(-130360812)]⟩,⟨[fr47,fr2,fr3,fr4,fr14,fr15,fr124,fr60,fr78,fr174,fr31,fr96,fr97,fr181],[6,199913040,499870359,141559011,982102239,13596705,524571870,241802592,(-835599840),311027970,572419842,(-1716160106),21726802,1287115233]⟩,⟨[fr47,fr2,fr28,fr3,fr4,fr14,fr15,fr16,fr60,fr78,fr89,fr96,fr97,fr187],[30,1462762455,896656647,2499351795,707795055,4910511195,67983525,239239860,775553568,239239860,92639451,624235394,108634010,936401556]⟩,⟨[fr47,fr41,fr2,fr28,fr3,fr4,fr14,fr15,fr124,fr75,fr76,fr78,fr31,fr98],[12,20440315,753857403,837636507,999740718,283118022,1964204478,27193410,73056477,86894284,118010441,280974846,168752421,43466528]⟩,⟨[fr192,fr1,fr41,fr19,fr48,fr4,fr5,fr15,fr6,fr49,fr59,fr26,fr50],[1,145784044,447871914,1221916128,703214580,142650247,633117751,340467004,95233252,50,639770694,1134005727,212249506]⟩,⟨[fr192,fr1,fr19,fr2,fr4,fr5,fr15,fr193,fr6,fr49,fr35,fr26,fr194],[1,145784044,133643052,1151716962,590522161,1080989665,340467004,447871914,95233252,50,640401162,686133813,11686451]⟩,⟨[fr192,fr1,fr41,fr2,fr3,fr4,fr20,fr5,fr15,fr6,fr49,fr63,fr62],[1,145784044,213467054,297848746,1221916128,377055107,234404860,633117751,340467004,95233252,50,95047076,322315261]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr5,fr15,fr6,fr49,fr59,fr43,fr197,fr63],[2,291568088,1181044322,2152850950,2553311948,1266235502,680934008,190466504,100,2420743364,2262330642,285300494,567149259]⟩,⟨[fr192,fr1,fr41,fr2,fr28,fr3,fr4,fr5,fr15,fr6,fr49,fr30,fr80],[1,145784044,23372902,1116098397,57873043,709506715,567149259,633117751,340467004,95233252,50,424499012,570282456]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr4,fr5,fr15,fr6,fr49,fr58,fr59,fr199],[1,145784044,447871914,366625969,1134005727,142650247,633117751,340467004,95233252,50,424499012,639770694,278715568]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr4,fr14,fr6,fr49,fr64,fr65,fr66,fr63],[1,145784044,447871914,322315261,899600867,377055107,340467004,95233252,50,(-297848746),234404860,47816257,95047076]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr5,fr15,fr88,fr6,fr49,fr200,fr197,fr63],[2,291568088,1181044322,2152850950,2553311948,3686978866,680934008,2420743364,190466504,100,2262330642,285300494,567149259]⟩,⟨[fr192,fr1,fr41,fr28,fr3,fr5,fr15,fr88,fr6,fr49,fr58,fr197,fr71],[1,145784044,590522161,54739846,1276655974,1788749587,340467004,1155631836,95233252,50,1131165321,142650247,282008031]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr4,fr5,fr15,fr6,fr49,fr58,fr200,fr59],[1,145784044,447871914,366625969,1134005727,142650247,633117751,340467004,95233252,50,424499012,278715568,639770694]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr14,fr6,fr49,fr30,fr201,fr64,fr202,fr66],[1,145784044,23372902,1076425475,1276655974,340467004,95233252,50,424499012,570282456,1210371682,567149259,47816257]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr4,fr5,fr15,fr88,fr6,fr49,fr58,fr203],[1,145784044,447871914,366625969,1134005727,142650247,1272888445,340467004,639770694,95233252,50,424499012,278715568]⟩,⟨[fr192,fr41,fr2,fr28,fr3,fr5,fr15,fr6,fr75,fr49,fr77,fr78,fr87,fr204],[2,1181044322,2213397612,109479692,290981306,1266235502,680934008,190466504,291568088,2553898830,1131165321,(-1131165321),567149259,1416465815]⟩,⟨[fr192,fr1,fr41,fr19,fr2,fr3,fr4,fr5,fr15,fr16,fr78,fr87,fr103,fr92],[3,437352132,164234902,1157412287,512613230,2794035853,1035932069,1899353253,1021401012,285699756,285699756,189907976,1179380840,571399362]⟩,⟨[fr192,fr41,fr2,fr28,fr4,fr5,fr15,fr6,fr77,fr104,fr78,fr87,fr94,fr95],[1,69870005,3105127233,720882655,520652156,633117751,340467004,95233252,378001909,1186794965,(-378001909),616646034,(-901787912),(-145784044)]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr205,fr6,fr16,fr76,fr78,fr59,fr93,fr92,fr11],[6,874704264,567551089,99511665,7659935844,95632514,47816257,523583255,2119680395,6786991926,7166597578,1692048186,5095261972,2042802024]⟩,⟨[fr192,fr1,fr135,fr14,fr15,fr6,fr76,fr78,fr59,fr93,fr92,fr206,fr26,fr207],[2,291568088,193838322,633117751,47816257,190466504,1568720966,4512324576,2420743364,1689013029,2749765188,672977138,2553311948,2249993934]⟩,⟨[fr192,fr1,fr19,fr135,fr14,fr15,fr6,fr78,fr59,fr92,fr113,fr206,fr26,fr208],[2,291568088,2531057470,1040806910,633117751,47816257,190466504,46745804,1333190650,93491508,1087552714,1279361600,2553311948,1128032124]⟩,⟨[fr192,fr1,fr41,fr3,fr14,fr15,fr6,fr78,fr59,fr93,fr92,fr112,fr62,fr114],[2,291568088,1181044322,4706162898,633117751,47816257,190466504,1131165321,2420743364,564016062,2262330542,1131165321,2152850950,845864827]⟩,⟨[fr192,fr1,fr19,fr3,fr14,fr15,fr16,fr78,fr59,fr93,fr92,fr112,fr113,fr91],[6,874704264,4858330222,7659935844,1899353253,143448771,571399512,3679195719,6462118778,1692048186,7358391138,2307684893,800111314,3394693749]⟩,⟨[fr192,fr1,fr41,fr19,fr135,fr3,fr14,fr15,fr6,fr49,fr78,fr59,fr208,fr136],[2,291568088,895743828,2152850950,848998024,2553311948,633117751,47816257,190466504,1697996148,(-848998024),2420743364,1128032124,1983296542]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr14,fr15,fr16,fr78,fr89,fr59,fr92,fr208,fr159],[18,2624112792,4095101368,9459175840,22979807532,5698059759,430346313,292203952,292203952,1983296542,21786690276,8517593172,10152289116,1421994584]⟩,⟨[fr192,fr1,fr19,fr3,fr14,fr15,fr16,fr78,fr59,fr93,fr92,fr153,fr91,fr154],[6,874704264,13145786774,7659935844,1899353253,143448771,6786991926,6786991926,10605847054,1692048186,13573983552,3343616962,12718082370,6215592414]⟩,⟨[fr192,fr1,fr14,fr15,fr60,fr89,fr59,fr93,fr92,fr207,fr159,fr231,fr26],[2,291568088,633117751,47816257,1644535552,1270139690,776207812,2608199966,5080558660,4088367808,190466504,984839196,2553311948]⟩,⟨[fr192,fr1,fr41,fr3,fr14,fr15,fr16,fr78,fr89,fr59,fr92,fr231,fr62,fr180],[10,1457840440,2591055112,18811654420,3165588755,239081285,952332520,952332520,943832014,12103716820,5679992596,1421994584,6045094680,5640160620]⟩,⟨[fr192,fr1,fr19,fr3,fr14,fr15,fr16,fr76,fr78,fr59,fr92,fr235,fr91,fr208],[18,2624112792,7968166568,22979807532,5698059759,430346313,1714198536,2831496042,10208686662,20330188348,9091388256,1456501928,860692626,10152289116]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr192,fr41,fr19,fr3,fr4,fr5,fr15,fr6,fr76,fr77,fr78,fr59,fr94,fr95],[3,779758946,472767879,2774907153,636987417,1899353253,1021401012,285699756,354820120,209036676,855423684,247018674,(-145785394),(-437352132)]⟩,⟨[fr192,fr41,fr19,fr2,fr3,fr4,fr5,fr15,fr6,fr77,fr78,fr96,fr97,fr121],[3,921686994,685659951,1456117902,2136230937,849879489,1899353253,1021401012,285699756,421928748,(-421928748),(-1135425734),145784044,425784144]⟩,⟨[fr192,fr19,fr3,fr4,fr5,fr15,fr6,fr59,fr96,fr97,fr236,fr119,fr123],[3,1607346945,3019003182,810964740,1899353253,1021401012,285699756,387256086,(-291568238),145784044,960601743,1343615742,35059353]⟩,⟨[fr192,fr41,fr19,fr3,fr4,fr205,fr16,fr76,fr78,fr59,fr96,fr97,fr237,fr11],[9,2519466691,77543112,8951831487,2538072279,143448771,857099268,1511380535,5247792102,597607251,3575357350,437352132,2681521050,3064203036]⟩,⟨[fr192,fr41,fr2,fr3,fr4,fr14,fr15,fr16,fr78,fr96,fr97,fr237,fr112,fr113],[6,1193940351,1043190891,5967887658,1692048186,1899353253,143448771,571399512,3689793096,6796449716,291568088,5097339312,1581165345,1537228239]⟩,⟨[fr192,fr41,fr2,fr4,fr14,fr15,fr16,fr76,fr78,fr96,fr97,fr237,fr26,fr238],[6,1647766956,7404563388,3666698370,1899353253,143448771,571399512,1039464528,3689793096,2638591604,291568088,3953595912,3993237474,3949300368]⟩,⟨[fr192,fr41,fr19,fr14,fr15,fr16,fr76,fr78,fr59,fr96,fr97,fr237,fr26,fr239],[6,1647766956,11000095110,1899353253,143448771,571399512,1039464528,3689793096,7262230092,2638591604,291568088,286897542,7659935844,3384096372]⟩,⟨[fr192,fr2,fr28,fr3,fr4,fr14,fr15,fr16,fr60,fr76,fr78,fr96,fr97,fr174],[6,1528845486,1032055486,5967887658,1692048186,1899353253,143448771,571399512,990827348,1699113104,3689793096,(-2700),291568088,1978945728]⟩,⟨[fr192,fr41,fr19,fr3,fr4,fr5,fr15,fr6,fr75,fr76,fr77,fr78,fr59,fr98],[3,779758946,472767879,2774907153,636987417,1899353253,1021401012,285699756,291566738,354820120,209036676,855423684,247018674,145785394]⟩,⟨[fr192,fr41,fr19,fr3,fr4,fr14,fr6,fr75,fr49,fr78,fr64,fr116,fr66,fr87],[1,447871914,228553317,852719895,423936079,340467004,95233252,145784044,427069926,(-140642916),(-485372634),(-140642916),47816257,141928048]⟩,⟨[fr192,fr1,fr41,fr19,fr3,fr14,fr6,fr78,fr115,fr64,fr116,fr66,fr93,fr92],[3,437352132,1343615742,1109596030,3829967922,1021401012,285699756,1273815568,2119680395,(-4847606534),1273815568,143448771,846024093,2547630986]⟩,⟨[fr192,fr41,fr19,fr3,fr4,fr14,fr6,fr78,fr115,fr64,fr116,fr66,fr94,fr95],[3,1343615742,827587999,2983943829,846024093,1021401012,285699756,145783444,709640240,(-2591542286),145783444,143448771,(-145785394),(-437352132)]⟩,⟨[fr192,fr41,fr19,fr3,fr4,fr14,fr6,fr78,fr115,fr64,fr116,fr66,fr96,fr97],[3,1343615742,827587999,2983943829,846024093,1021401012,285699756,145783444,709640240,(-2591542286),145783444,143448771,(-1350),145784044]⟩,⟨[fr192,fr41,fr19,fr3,fr4,fr14,fr6,fr75,fr78,fr115,fr64,fr116,fr66,fr98],[3,1343615742,827587999,2983943829,846024093,1021401012,285699756,291566738,145783444,709640240,(-2591542286),145783444,143448771,145785394]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr192,fr1,fr12,fr3,fr14,fr15,fr16,fr60,fr78,fr89,fr59,fr92,fr233,fr234,fr208],[70,10204883080,38398222816,89365918180,22159121285,1673568995,6666327640,8876142264,13776300560,10872807850,75849875476,71043829020,1421994584,1421994584,96360907700]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE64_0_63:EvenRules53 64 ⟨113790800,6885905,-101354266,47186337,35590650,-82776387,-47007739,7974662,10863401,71238824,0,150000500,251137,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 0 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 3 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay ez erz az d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 8 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 9 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases splitMultiple53 hb0 (by decide) (0) with d0x0|d0x0
  ·rcases step53 w (1) with d1x0|d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.hv.1 h.q.hs re ie d1x0 d2x0 d3x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 b (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ h.q.hc h.q.hi h.so re un ut yn hg hw d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg d0x0 d3x0 d3x2 d3x5
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d0x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 1 d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 6 ζ h.q.hv.1 h.q.hv.2 h.bi h.so un yn cm hg ie lm la high.eq d2x0
   ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d1x2 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so um ay hg high.eq d0x0 d1x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 8 ζ h.q.hc h.q.hv.2 h.bi uv ay ie high.eq high.w5 d0x0 d1x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 9 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so um ay lm high.eq d0x0 d1x2 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 10 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so um ay lm high.eq d0x0 d1x2 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 11 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so um ay cm lm high.eq d0x0 d1x2 d3x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases step53 r (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 12 ζ h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut yn cm hg ie la high.eq d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (25) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 2 h.q.he.2 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 13 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq d1x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 14 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 15 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 16 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 yn high.eq high.w2 d1x0 d2x0 d4x0 d4x1 d4x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 17 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn la high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases step53 r (128) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 18 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 19 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d2x0 d2x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 20 ζ h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut ay high.eq high.w2 d2x0 d2x1 d4x0 d5x0 d6x0
      ·rcases step53 k (127) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d2x0 d2x1 d4x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 22 ζ h.q.he.2 h.bi h.pay.pole.1 ut ya high.eq d0x1 d0x2 d2x0 d2x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 3 ya d4x0 d6x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm la high.eq d0x1 d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d0x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 24 ζ h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 ut yn cm hg high.eq d1x0 d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 lm high.eq d0x1 d1x0 d3x0 d4x0 d5x0
       ·rcases step53 k (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq d0x1 d0x2 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.hv.1 h.q.hv.2 high.w5 d0x1 d4x0 d5x0 d6x0 d7x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.he.2 h.q.hi h.b0 h.so ay d0x2 d3x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 25 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x1 d1x0 d2x0 d4x0 d5x0 d7x0 d8x0
         ·rcases splitGap53 h.q.hp (by decide) (22) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 0 h.q.he.2 d3x0 d6x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 26 ζ h.q.hc h.pay.pole.1 ut ya high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d7x0 d8x0 d9x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 27 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d0x2 d2x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 28 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x1 d1x0 d2x0 d4x0 d8x0 d9x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 29 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 30 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 31 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x1 d1x0 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 1 h.q.he.2 h.bi d0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d0x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d1x0 d4x0
      ·rcases step53 k (52) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d3x0 d4x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 ie high.w2 d0x1 d6x0 d6x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d1x0 d3x0 d3x1
     ·rcases step53 w (257) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d1x0 d3x0 d3x1 d4x0
      ·rcases step53 r (129) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 4 h.q.he.2 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d3x0 d3x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d1x0 d3x1
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 ay ie lm high.eq d0x1 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d0x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d1x0 d4x0
      ·rcases step53 k (52) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d3x0 d4x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 ie high.w2 d0x1 d6x0 d6x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d1x0 d3x0 d3x1
     ·rcases step53 w (257) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d1x0 d3x0 d3x1 d4x0
      ·rcases step53 r (129) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 4 h.q.he.2 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d3x0 d3x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d1x0 d3x1
theorem stableE64_1_63:EvenRules53 64 ⟨2353081449,1076425475,-1210371682,564016062,424499012,-988514474,-567149259,95233252,145784044,540642560,0,150000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 10 ζ h.q.hc h.q.hv.1 h.bi h.so yn ay ez ezr erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 11 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 h.oddLimit un yn ezr d0x0 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay erz az d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay erz az d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay erz az d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay erz az d3x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 h.q.he.2 d0x0 d1x1 d1x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay erz az d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 16 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az hz.hw d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 17 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 k (0) with d2x0|d2x0
    ·rcases splitMultiple53 hb0 (by decide) (0) with d3x0|d3x0
     ·rcases step53 b (0) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.so un ut yn hg d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.hi h.q.hv.1 h.so un ut ue yn hg d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so re un ut yn hg d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.hv.1 h.q.hv.2 hw d2x0 d3x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 2 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d1x0 d4x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 3 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d2x0 d3x0 d3x3 d3x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d2x0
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
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut yn cm hg la high.eq d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ay high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut yn la hw high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi av yn ay lm high.eq d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (21) with d4x0|d4x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.ha h.pay.pole.1 ut yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.q.hi h.q.ha h.pay.pole.1 ut yn high.eq d0x0 d2x0 d3x2 d4x0 d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (20) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x0 d2x0 d3x1 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases step53 k (53) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases step53 r (43) with d5x0|d5x0
       ·rcases step53 p (189) with d6x0|d6x0
        ·rcases step53 w (85) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 3 h.q.he.2 hg high.eq d0x0 d3x2 d3x3 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 6 h.q.he.2 lm high.eq d0x0 d2x0 d3x1 d5x0 d7x0
        ·rcases step53 w (85) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.bi h.pay.pole.1 ut yn hg high.eq d0x0 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 6 h.q.he.2 lm high.eq d0x0 d2x0 d3x1 d5x0 d7x0
       ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk0 5 h.q.he.2 d5x0 d6x0
        ·rcases step53 p (151) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk7 0 ay high.eq d0x0 d1x0 d2x0 d3x1 d3x3 d4x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d4x0 d8x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d3x1 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d4x0 d8x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 ay ie lm high.eq d3x1 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d4x0 d5x0
       ·rcases step53 p (404) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hv.1 ay ie lm high.eq d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 7 h.q.hv.1 ya hg ie lm d5x0 d8x0 d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.pay.pole.1 ut ie high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 8 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d9x0 d10x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d2x0 d3x3 d6x0 d7x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hv.1 ay ie lm high.eq d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 7 h.q.hv.1 ya hg ie lm d5x0 d8x0 d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.pay.pole.1 ut ie high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d9x0 d10x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d2x0 d3x2 d5x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 ay ie lm high.eq d3x1 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d4x0 d5x0
       ·rcases step53 p (404) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hv.1 ay ie lm high.eq d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 7 h.q.hv.1 ya hg ie lm d5x0 d8x0 d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.pay.pole.1 ut ie high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 8 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d9x0 d10x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d2x0 d3x3 d6x0 d7x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 4 h.q.hv.1 ay ie lm high.eq d1x0 d2x0 d5x0 d7x0 d8x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 7 h.q.hv.1 ya hg ie lm d5x0 d8x0 d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.pay.pole.1 ut ie high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d9x0 d10x0
            ·rcases step53 k (52) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d9x0 d10x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay lm high.eq d0x0 d2x0 d3x2 d5x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·rcases step53 w (256) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut yn la high.eq d2x0 d2x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hi h.bi h.so un ut yn d0x0 d2x0 d2x1 d3x0 d4x0 d5x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.he.2 h.q.hi h.bi h.so av ay lm high.eq d0x0 d2x0 d2x1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay high.eq d2x0 d2x1 d3x0 d4x1 d4x2
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases step53 k (128) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay lm high.eq d2x0 d2x1 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.he.2 h.q.hi h.pay.pole.1 ut ay lm high.eq d0x0 d2x0 d2x1 d3x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk1 2 h.q.he.2 h.bi d0x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d2x0 d2x1 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d2x0 d2x1 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.he.2 h.q.hi h.bi h.so un ut yn cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableE6463

section ProofsStableE3263
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 157439337 (.sub (.v 0) (.v 1))) (.mul 28708200 (.v 1))) (.mul (-185136344) (.v 2))) (.mul 60427665 (.v 3))) (.mul 39249377 (.sub (.v 4) (.v 5)))) (.mul (-99676442) (.v 6))) (.mul (-56097491) (.sub (.v 7) (.v 5)))) (.mul 9602809 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 12518540 (.v 11))) (.mul 150000500 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr5:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr7:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr12:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr15:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr16:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr17:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr18:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr19:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr20:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr21:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr22:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr23:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr24:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr25:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def Bfr26:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr27:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr28:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr29:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr30:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr31:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr32:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr33:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr34:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr35:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr36:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr37:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr38:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr39:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def Bfr40:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def Bfr41:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def Bfr42:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr43:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr44:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr45:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr46:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr47:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr48:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr49:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr50:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr51:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr52:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr53:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr54:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr55:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr56:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 157439337 (.sub (.v 0) (.v 1))) (.mul 28708200 (.v 1))) (.mul (-185136344) (.v 2))) (.mul 60427665 (.v 3))) (.mul 39249377 (.sub (.v 4) (.v 5)))) (.mul (-99676442) (.v 6))) (.mul (-56097491) (.sub (.v 7) (.v 5)))) (.mul 9602809 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 12518540 (.v 11))) (.mul 87817156 (.v 6))) (.mul 150000500 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr57:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr58:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def Bfr59:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 1)))
private noncomputable def Bfr60:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr61:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def Bfr62:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def Bfr63:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr64:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr65:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def Bfr66:FQ.R:=.le (.mul 32 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr67:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr68:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr69:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr70:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr71:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr72:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 0))
private noncomputable def Bfr73:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def Bfr74:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 0))
private noncomputable def Bfr76:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr77:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def Bfr78:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def Bfr79:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def Bfr80:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def Bfr81:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr82:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr83:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr84:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def Bfr85:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def Bfr86:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr87:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr88:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def Bfr89:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr90:FQ.R:=.le (.mul 32 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr91:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def Bfr92:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def Bfr93:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr94:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr95:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def Bfr96:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def Bfr97:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr98:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def Bfr99:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr100:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr101:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def Bfr102:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr103:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def Bfr104:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def Bfr105:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr106:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def Bfr107:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr108:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def Bfr109:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def Bfr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr111:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr112:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr113:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def Bfr114:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def Bfr115:FQ.R:=.le (.mul 4 (.k 32)) (.v 7)
private noncomputable def Bfr116:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr117:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr118:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr119:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr120:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr121:FQ.R:=.eq (.v 5) (.mul 3 (.k 32))
private noncomputable def Bfr122:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def Bfr123:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def Bfr124:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def Bfr125:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr126:FQ.R:=.le (.v 4) (.k 64)
private noncomputable def Bfr127:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 7))
private noncomputable def Bfr128:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 4)
private noncomputable def Bfr129:FQ.R:=.le (.mul 32 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr130:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr131:FQ.R:=.le (.v 3) (.k 63)
private noncomputable def Bfr132:FQ.R:=.le (.add (.k 63) (.k 1)) (.v 3)
private noncomputable def Bfr133:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr134:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def Bfr135:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def Bfr136:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr137:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def Bfr138:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr139:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr140:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr141:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr142:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def Bfr143:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr144:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def Bfr145:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr146:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr147:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def Bfr148:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def Bfr149:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr150:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr151:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def Bfr152:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr153:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def Bfr154:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr155:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr156:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr157:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def Bfr158:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr159:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr160:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr161:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr162:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def Bfr163:FQ.R:=.le (.k 32) (.v 9)
private noncomputable def Bfr164:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr165:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def Bfr166:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.k 0)
private noncomputable def Bfr167:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def Bfr168:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr169:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr170:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def Bfr171:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def Bfr172:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr173:FQ.R:=.le (.v 2) (.k 22)
private noncomputable def Bfr174:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def Bfr175:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def Bfr176:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr177:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def Bfr178:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr179:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 0)
private noncomputable def Bfr180:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 11))
private noncomputable def Bfr181:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr182:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def Bfr183:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr184:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.k 1)) (.v 2)) (.v 4)) (.k 0)
private noncomputable def Bfr185:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def Bfr186:FQ.R:=.le (.v 1) (.k 23)
private noncomputable def Bfr187:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 32 (.k 2))
private noncomputable def Bfr188:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr189:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr190:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 0)
private noncomputable def Bfr191:FQ.R:=.le (.v 3) (.k 46)
private noncomputable def Bfr192:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 1)
private noncomputable def Bfr193:FQ.R:=.le (.v 2) (.k 46)
private noncomputable def Bfr194:FQ.R:=.le (.v 0) (.k 22)
private noncomputable def Bfr195:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def Bfr196:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr197:FQ.R:=.le (.v 7) (.k 46)
private noncomputable def Bfr198:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr199:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def Bfr200:FQ.R:=.le (.v 2) (.k 25)
private noncomputable def Bfr201:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 0)
private noncomputable def Bfr202:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 12))
private noncomputable def Bfr203:FQ.R:=.eq (.v 9) (.k 32)
private noncomputable def Bfr204:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 6)
private noncomputable def Bfr205:FQ.R:=.le (.v 3) (.k 22)
private noncomputable def Bfr206:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr207:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 4))
private noncomputable def Bfr208:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr210:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def Bfr211:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr212:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def Bfr213:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr214:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def Bfr215:FQ.R:=.eq (.v 9) (.mul 3 (.k 32))
private noncomputable def Bfr216:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def Bfr217:FQ.R:=.le (.v 7) (.k 129)
private noncomputable def Bfr218:FQ.R:=.eq (.v 6) (.mul 3 (.k 32))
private noncomputable def Bfr219:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 4)
private noncomputable def Bfr220:FQ.R:=.le (.v 2) (.k 65)
private noncomputable def Bfr221:FQ.R:=.le (.add (.k 65) (.k 1)) (.v 4)
private noncomputable def Bfr222:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 319817940 (.sub (.v 0) (.v 1))) (.mul 159896971 (.v 1))) (.mul (-247709093) (.v 2))) (.mul 65171688 (.v 3))) (.mul 58683459 (.sub (.v 4) (.v 5)))) (.mul (-20439507) (.v 6))) (.mul (-70872284) (.sub (.v 7) (.v 5)))) (.mul 10614011 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17503286 (.v 11))) (.mul 150000500 (.v 10))) (.k 0)
private noncomputable def Bfr223:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 319817940 (.sub (.v 0) (.v 1))) (.mul 159896971 (.v 1))) (.mul (-247709093) (.v 2))) (.mul 65171688 (.v 3))) (.mul 58683459 (.sub (.v 4) (.v 5)))) (.mul (-20439507) (.v 6))) (.mul (-70872284) (.sub (.v 7) (.v 5)))) (.mul 10614011 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17503286 (.v 11))) (.mul 50 (.v 6))) (.mul 150000500 (.v 10))) (.mul 257874 (.v 12))) (.k 0)
private noncomputable def Bfr224:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr225:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr226:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 32 (.k 0))
private noncomputable def Bfr227:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def Bfr228:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def Bfr229:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr230:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr231:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def Bfr232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def Bfr233:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def Bfr234:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr235:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def Bfr236:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr237:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def Bfr238:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 1) (.v 2))
private noncomputable def Bfr239:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.v 2)) (.v 4))
private noncomputable def Bfr240:FQ.R:=.le (.v 0) (.k 21)
private noncomputable def Bfr241:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3)))
private noncomputable def Bfr242:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def Bfr243:FQ.R:=.le (.v 7) (.k 43)
private noncomputable def Bfr244:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 7)
private noncomputable def Bfr245:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr246:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr247:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 0))
private noncomputable def Bfr248:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def Bfr249:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def Bfr250:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def Bfr251:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def Bfr252:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr26,Bfr27,Bfr28],[1,1,1]⟩,⟨[Bfr189,Bfr190,Bfr180],[1,1,1]⟩,⟨[Bfr189,Bfr201,Bfr202],[1,1,1]⟩,⟨[Bfr210,Bfr211,Bfr212],[1,1,1]⟩,⟨[Bfr233,Bfr234,Bfr235],[1,2,1]⟩]
private theorem Bfrk0:FQ.allOk 2 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr192,Bfr193,Bfr194,Bfr195],[2,2,2,1]⟩,⟨[Bfr19,Bfr27,Bfr245,Bfr44],[2,1,1,3]⟩]
private theorem Bfrk1:FQ.allOk 3 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr82,Bfr3,Bfr154,Bfr44,Bfr70],[3,2,1,1,2]⟩,⟨[Bfr37,Bfr225,Bfr226,Bfr22,Bfr41],[2,1,1,3,2]⟩]
private theorem Bfrk2:FQ.allOk 4 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr37,Bfr38,Bfr39,Bfr40,Bfr41],[1,2,2,1,1]⟩,⟨[Bfr60,Bfr76,Bfr77,Bfr78,Bfr79],[2,2,2,2,1]⟩,⟨[Bfr76,Bfr77,Bfr78,Bfr86,Bfr79],[2,2,2,(-2),1]⟩,⟨[Bfr76,Bfr77,Bfr91,Bfr86,Bfr79],[2,2,2,(-2),1]⟩]
private theorem Bfrk3:FQ.allOk 5 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr60,Bfr61,Bfr62,Bfr63,Bfr64,Bfr65,Bfr66],[12,2,12,12,10,22,7]⟩,⟨[Bfr82,Bfr60,Bfr76,Bfr13,Bfr120,Bfr121,Bfr122],[5,3,3,3,1,(-4),6]⟩,⟨[Bfr82,Bfr13,Bfr135,Bfr120,Bfr136,Bfr27,Bfr137],[19,6,8,2,3,3,12]⟩,⟨[Bfr82,Bfr19,Bfr155,Bfr140,Bfr86,Bfr156],[2,1,1,1,(-3),1]⟩,⟨[Bfr174,Bfr175,Bfr176,Bfr177,Bfr178,Bfr179,Bfr180],[2,1,1,2,2,4,1]⟩,⟨[Bfr60,Bfr174,Bfr175,Bfr176,Bfr177,Bfr178,Bfr181],[4,2,1,1,2,2,3]⟩,⟨[Bfr158,Bfr155,Bfr161,Bfr86,Bfr156],[1,1,1,(-5),1]⟩,⟨[Bfr2,Bfr135,Bfr183,Bfr184,Bfr185,Bfr186,Bfr187],[1,2,(-1),1,2,1,1]⟩,⟨[Bfr2,Bfr135,Bfr183,Bfr184,Bfr185,Bfr191,Bfr187],[2,4,(-2),2,2,2,1]⟩,⟨[Bfr2,Bfr135,Bfr183,Bfr184,Bfr191,Bfr179,Bfr187],[2,4,(-2),2,2,2,1]⟩,⟨[Bfr60,Bfr76,Bfr158,Bfr198,Bfr177,Bfr199,Bfr200],[5,3,2,1,4,5,4]⟩,⟨[Bfr183,Bfr238,Bfr177,Bfr239,Bfr240,Bfr241],[1,1,2,1,2,1]⟩,⟨[Bfr60,Bfr174,Bfr175,Bfr246,Bfr177,Bfr176,Bfr247],[4,2,1,3,2,1,2]⟩]
private theorem Bfrk4:FQ.allOk 6 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr64,Bfr2,Bfr29,Bfr60,Bfr71,Bfr72,Bfr73,Bfr74],[2,7,3,1,1,1,3,2]⟩,⟨[Bfr60,Bfr76,Bfr157,Bfr158,Bfr159,Bfr160,Bfr161,Bfr137],[6,4,2,2,2,3,3,3]⟩,⟨[Bfr60,Bfr76,Bfr63,Bfr168,Bfr169,Bfr170,Bfr171,Bfr172],[10,4,6,2,2,8,10,5]⟩,⟨[Bfr60,Bfr157,Bfr158,Bfr159,Bfr160,Bfr161,Bfr141,Bfr173],[6,2,6,2,3,3,1,4]⟩,⟨[Bfr60,Bfr76,Bfr63,Bfr168,Bfr170,Bfr173,Bfr208,Bfr172],[10,4,6,2,8,10,2,5]⟩,⟨[Bfr60,Bfr76,Bfr158,Bfr159,Bfr160,Bfr218,Bfr219,Bfr220],[3,2,1,1,3,2,3,3]⟩,⟨[Bfr82,Bfr76,Bfr160,Bfr155,Bfr86,Bfr156,Bfr218,Bfr251],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem Bfrk5:FQ.allOk 7 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr2,Bfr29,Bfr12,Bfr60,Bfr110,Bfr111,Bfr112,Bfr113,Bfr114],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Bfr2,Bfr29,Bfr12,Bfr60,Bfr110,Bfr111,Bfr112,Bfr113,Bfr115],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Bfr19,Bfr138,Bfr139,Bfr136,Bfr140,Bfr27,Bfr141,Bfr142,Bfr143],[8,6,3,1,3,4,9,6,6]⟩,⟨[Bfr60,Bfr138,Bfr158,Bfr213,Bfr139,Bfr161,Bfr143],[3,1,3,1,2,2,1]⟩,⟨[Bfr19,Bfr138,Bfr139,Bfr27,Bfr141,Bfr142,Bfr136,Bfr140,Bfr143],[8,6,3,4,9,6,1,3,6]⟩]
private theorem Bfrk6:FQ.allOk 8 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr64,Bfr19,Bfr2,Bfr60,Bfr71,Bfr144,Bfr145,Bfr146,Bfr147,Bfr148],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[Bfr2,Bfr29,Bfr60,Bfr71,Bfr144,Bfr164,Bfr145,Bfr166,Bfr182,Bfr148],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[Bfr2,Bfr29,Bfr60,Bfr71,Bfr144,Bfr164,Bfr145,Bfr166,Bfr205,Bfr148],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[Bfr64,Bfr2,Bfr29,Bfr230,Bfr60,Bfr71,Bfr144,Bfr145,Bfr231,Bfr148],[5,7,3,3,1,1,6,(-3),5,1]⟩]
private theorem Bfrk7:FQ.allOk 9 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr2,Bfr29,Bfr60,Bfr71,Bfr162,Bfr163,Bfr164,Bfr165,Bfr166,Bfr167,Bfr148],[21,4,3,3,1,8,5,(-4),5,1,3]⟩,⟨[Bfr2,Bfr60,Bfr71,Bfr162,Bfr164,Bfr165,Bfr203,Bfr204,Bfr205,Bfr206,Bfr207],[7,1,1,3,3,3,6,4,2,3,3]⟩,⟨[Bfr2,Bfr29,Bfr60,Bfr71,Bfr214,Bfr164,Bfr165,Bfr166,Bfr215,Bfr216,Bfr131],[21,8,3,3,1,1,(-2),1,(-4),1,6]⟩]
private theorem Bfrk8:FQ.allOk 10 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11],[3,37555620,150812616,298375855,87817556,33736958,28808427,175633312,3536256,86122800,(-5647883),507618354]⟩,⟨[Bfr0,Bfr1,Bfr12,Bfr2,Bfr13,Bfr4,Bfr14,Bfr15,Bfr16,Bfr7,Bfr10,Bfr17,Bfr18],[1,12518540,129077632,558542278,131088641,128731137,168027366,1178752,9602809,228754074,(-91839264),9602809,279271064]⟩,⟨[Bfr0,Bfr1,Bfr19,Bfr3,Bfr14,Bfr5,Bfr20,Bfr6,Bfr8,Bfr10,Bfr21,Bfr22],[1,12518540,28708200,128731137,169206118,7108270,182778840,9602809,92568172,56097491,116524556,116525156]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr14,Bfr20,Bfr16,Bfr8,Bfr9,Bfr10,Bfr17,Bfr24,Bfr25],[1,12518540,7108270,128731137,169206118,125362440,87816956,63859972,28708200,(-148244621),87816956,94925826,78214147]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr10,Bfr17,Bfr30,Bfr31],[3,37555620,450,127720094,279271064,106922347,504082098,3536256,28808427,3753272,28808427,185034467,113994859]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr14,Bfr15,Bfr16,Bfr7,Bfr9,Bfr10,Bfr17,Bfr32,Bfr33],[1,12518540,110458753,128731137,168027366,1178752,8424057,79392899,108101099,(-68851722),8424057,1178752,87817556]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr7,Bfr10,Bfr34,Bfr35,Bfr36],[1,12518540,171309382,64538816,64192321,168027366,1178752,9602809,99676442,105799202,123496841,66549825,85654616]⟩,⟨[Bfr0,Bfr1,Bfr3,Bfr14,Bfr15,Bfr16,Bfr42,Bfr10,Bfr35,Bfr43,Bfr44,Bfr31,Bfr45],[3,37555620,386193411,504082098,3536256,218695012,43062300,(-93464839),87816356,87818156,555409032,299029326,189886585]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr14,Bfr15,Bfr7,Bfr9,Bfr43,Bfr46],[1,12518540,16189660,4992271,111883023,16848114,168027366,1178752,44237405,39249377,26731437,9602809]⟩,⟨[Bfr0,Bfr1,Bfr29,Bfr3,Bfr14,Bfr6,Bfr47,Bfr48,Bfr49,Bfr50,Bfr51,Bfr52],[1,12518540,31719465,128731137,169206118,9602809,60427665,32561549,2357504,99676442,39249377,56097491]⟩,⟨[Bfr0,Bfr1,Bfr12,Bfr2,Bfr29,Bfr3,Bfr20,Bfr15,Bfr6,Bfr16,Bfr9,Bfr42,Bfr53],[2,25037080,1200,204069392,175633912,257462274,672109464,338412236,2357504,16848114,199354084,16848114,60427665]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr7,Bfr54,Bfr55],[6,75111240,172245600,247196236,539336510,233050312,2016328392,1015236708,57616854,425813052,131961628,117748131]⟩,⟨[Bfr222,Bfr1,Bfr12,Bfr19,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr8,Bfr9,Bfr67],[2,35006572,76486703,112877686,254670250,65171688,748423770,342457044,21228022,40794038,76571679,1201]⟩]
private theorem Bfrk9:FQ.allOk 12 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr57,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr58,Bfr44,Bfr59],[2,25037080,23718572,141937684,131961628,223766046,33696228,672109464,338412236,19205618,100,93550092,39249377]⟩,⟨[Bfr56,Bfr1,Bfr19,Bfr4,Bfr5,Bfr20,Bfr15,Bfr6,Bfr58,Bfr67,Bfr44,Bfr22,Bfr27],[1,12518540,43927046,28707400,11859286,336054732,169206118,9602809,50,27390091,70306744,3012865,100023737]⟩,⟨[Bfr56,Bfr1,Bfr3,Bfr5,Bfr20,Bfr15,Bfr6,Bfr58,Bfr68,Bfr44,Bfr69,Bfr22,Bfr70],[1,12518540,184829428,39249377,336054732,169206118,9602809,50,27390091,157746253,56097491,60427665,56098291]⟩,⟨[Bfr56,Bfr1,Bfr2,Bfr29,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr58,Bfr68,Bfr75,Bfr31],[6,75111240,115234608,233045512,539336510,233050312,2016328392,1015236708,57616854,300,60805912,51767317,131961628]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr48,Bfr80,Bfr81,Bfr49,Bfr82],[1,12518540,11859286,28708200,128731137,169206118,9602809,50,185136344,39249377,56097491,2357504,51767317]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr48,Bfr80,Bfr49,Bfr83,Bfr84],[1,12518540,11859286,28708200,128731137,169206118,9602809,50,185136344,39249377,2357504,56097491,60427665]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr3,Bfr4,Bfr14,Bfr6,Bfr58,Bfr48,Bfr49,Bfr75,Bfr85],[2,25037080,23718572,141937684,157785232,99677042,338412236,19205618,100,(-170373164),4715008,39249377,65980814]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr88,Bfr89,Bfr75],[2,25037080,57414800,57416400,257462274,1042382152,338412236,370272688,19205618,100,233050312,33696228,56097491]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr89,Bfr90],[2,25037080,57414800,175633912,257462274,866748240,338412236,194638776,19205618,100,233050312,33696228,60427665]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr58,Bfr67,Bfr88,Bfr44],[1,12518540,11859286,44237405,111883023,16848114,336054732,169206118,9602809,50,39249377,26731437,73506483]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr88,Bfr48,Bfr81,Bfr49,Bfr75],[2,25037080,23718572,57416400,257462274,338412236,19205618,100,131961628,370272688,33696228,4715008,39249377]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr92,Bfr93,Bfr75],[2,25037080,57414800,57416400,257462274,1042382152,338412236,370272688,19205618,100,233050312,33696228,56097491]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr93,Bfr90],[2,25037080,57414800,175633912,257462274,866748240,338412236,194638776,19205618,100,233050312,33696228,60427665]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr58,Bfr67,Bfr92,Bfr44],[1,12518540,11859286,44237405,111883023,16848114,336054732,169206118,9602809,50,39249377,26731437,73506483]⟩,⟨[Bfr56,Bfr1,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr68,Bfr94,Bfr95,Bfr48,Bfr81,Bfr49],[1,12518540,56098291,128731137,169206118,9602809,50,27390091,39249377,51767317,157746253,56097491,2357504]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr29,Bfr3,Bfr4,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr96],[1,12518540,11859286,44237405,111883023,16848114,409561215,169206118,73506483,9602809,50,39249377,26731437]⟩,⟨[Bfr56,Bfr2,Bfr29,Bfr3,Bfr4,Bfr97,Bfr16,Bfr98,Bfr58,Bfr68,Bfr99,Bfr100,Bfr101,Bfr11],[12,9489641,597479151,996209651,176567987,9430016,115233708,150222480,50079560,173952642,130266071,185998003,310603902,2030473416]⟩,⟨[Bfr56,Bfr23,Bfr2,Bfr29,Bfr102,Bfr14,Bfr15,Bfr6,Bfr98,Bfr58,Bfr100,Bfr101,Bfr103,Bfr104],[2,106238724,344697734,200045874,24411962,336054732,2357504,19205618,25037080,331323378,128731137,(-153143099),68303472,211251289]⟩,⟨[Bfr56,Bfr1,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr68,Bfr101,Bfr103,Bfr105,Bfr106],[6,75111240,900,98606186,558542128,213844694,1008164196,7072512,57616854,156834002,57616854,32561699,227989718,115233408]⟩,⟨[Bfr56,Bfr2,Bfr29,Bfr4,Bfr14,Bfr15,Bfr6,Bfr68,Bfr100,Bfr107,Bfr101,Bfr103,Bfr108,Bfr109],[2,669552464,257460674,108284910,336054732,2357504,19205618,50870110,74588682,240981782,(-74588682),122445927,(-174214544),(-25037080)]⟩,⟨[Bfr56,Bfr1,Bfr29,Bfr3,Bfr14,Bfr15,Bfr6,Bfr68,Bfr101,Bfr116,Bfr117,Bfr118,Bfr119,Bfr106],[18,225333720,539154752,2317160466,3024492588,21217536,172850562,350627184,800239620,496973568,345461636,454777984,543848985,1600478340]⟩,⟨[Bfr56,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr6,Bfr68,Bfr100,Bfr101,Bfr117,Bfr118,Bfr108,Bfr109],[6,221385288,485873636,76052804,1008164196,7072512,57616854,99177698,105230191,25035880,65142973,65123098,(-25039780),(-75111240)]⟩,⟨[Bfr56,Bfr2,Bfr3,Bfr14,Bfr15,Bfr6,Bfr68,Bfr99,Bfr100,Bfr116,Bfr123,Bfr124,Bfr125,Bfr126],[6,762423456,409820832,1008164196,7072512,57616854,526901736,60427665,181282995,155301951,(-291785120),25037080,356346792,794020422]⟩,⟨[Bfr56,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr6,Bfr68,Bfr100,Bfr101,Bfr123,Bfr124,Bfr127],[30,1367942808,1693074072,2168836038,901328304,5040820980,35362560,288084270,40106304,395884884,(-395884884),(-1042142068),125185400,390798213]⟩,⟨[Bfr56,Bfr23,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr101,Bfr123,Bfr124,Bfr44,Bfr25,Bfr128,Bfr129],[6,71155716,172249200,772386822,1008164196,7072512,699150936,699150936,1348227412,25037080,1110818064,641534082,1297213188,181282995]⟩,⟨[Bfr56,Bfr23,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr130,Bfr101,Bfr123,Bfr124,Bfr32,Bfr131],[3,35577858,1074709992,485956608,100152807,286040604,504082098,3536256,117748131,(-117748131),(-260533492),12518540,146556558,390798213]⟩,⟨[Bfr56,Bfr3,Bfr14,Bfr15,Bfr130,Bfr101,Bfr117,Bfr118,Bfr123,Bfr124,Bfr125,Bfr44,Bfr32,Bfr132],[6,772386822,1008164196,7072512,43064700,146760123,103700223,86124600,243445786,25037080,2606739,1024693464,100681554,362565990]⟩,⟨[Bfr56,Bfr23,Bfr29,Bfr3,Bfr4,Bfr14,Bfr6,Bfr101,Bfr116,Bfr123,Bfr124,Bfr48,Bfr133,Bfr49],[6,71155716,320582861,591103827,181282995,1015236708,57616854,25035880,130266071,(-2700),25037080,(-455961061),25035880,14145024]⟩,⟨[Bfr56,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr6,Bfr98,Bfr68,Bfr100,Bfr101,Bfr118,Bfr134],[6,195428919,156242315,485873636,76052804,1008164196,7072512,57616854,50071460,294606617,105230191,25035880,130266071,25039780]⟩,⟨[Bfr56,Bfr1,Bfr19,Bfr14,Bfr15,Bfr101,Bfr149,Bfr44,Bfr27,Bfr150,Bfr106,Bfr151,Bfr32,Bfr119],[2,25037080,587335890,336054732,2357504,233050312,136228608,506501296,257462274,432404396,466100524,233050312,19205618,60427665]⟩,⟨[Bfr56,Bfr1,Bfr23,Bfr19,Bfr2,Bfr4,Bfr14,Bfr15,Bfr16,Bfr58,Bfr101,Bfr152,Bfr27,Bfr103],[2,25037080,479698008,101033980,294836434,223274710,336054732,2357504,19205618,417568300,(-208784100),227989718,34187564,162847045]⟩,⟨[Bfr56,Bfr1,Bfr19,Bfr14,Bfr15,Bfr16,Bfr99,Bfr101,Bfr149,Bfr44,Bfr27,Bfr106,Bfr153,Bfr119],[18,225333720,1178181248,3024492588,21217536,172850562,648606594,2097452808,145046482,3477500674,2317160466,1600478340,21217536,543848985]⟩]
private theorem Bfrk10:FQ.allOk 13 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr56,Bfr19,Bfr4,Bfr14,Bfr15,Bfr6,Bfr99,Bfr100,Bfr101,Bfr149,Bfr44,Bfr27,Bfr108,Bfr109],[36,1128042550,847115037,6048985176,42435072,345701124,390798213,240582933,931811706,68148950,2382265454,3306040029,(-150238680),(-450667440)]⟩,⟨[Bfr56,Bfr19,Bfr4,Bfr14,Bfr15,Bfr6,Bfr99,Bfr100,Bfr101,Bfr149,Bfr44,Bfr27,Bfr123,Bfr124],[36,1128042550,847115037,6048985176,42435072,345701124,390798213,240582933,931811706,68148950,2382265454,3306040029,(-16200),150222480]⟩,⟨[Bfr56,Bfr19,Bfr4,Bfr14,Bfr15,Bfr6,Bfr98,Bfr99,Bfr100,Bfr101,Bfr149,Bfr44,Bfr27,Bfr134],[36,1128042550,847115037,6048985176,42435072,345701124,300428760,390798213,240582933,931811706,68148950,2382265454,3306040029,150238680]⟩,⟨[Bfr56,Bfr1,Bfr29,Bfr3,Bfr14,Bfr15,Bfr130,Bfr68,Bfr99,Bfr188,Bfr106,Bfr46,Bfr44,Bfr119],[30,375556200,1656554560,3861934110,5040820980,35362560,96853758,1074807878,32284586,699150936,2667463900,384938028,2822727882,906414975]⟩,⟨[Bfr56,Bfr1,Bfr3,Bfr14,Bfr15,Bfr16,Bfr68,Bfr101,Bfr188,Bfr106,Bfr44,Bfr196,Bfr197,Bfr119],[2,25037080,257462274,336054732,2357504,19205618,122767550,19205618,36036790,182558296,247505138,74412542,33660744,60427665]⟩,⟨[Bfr56,Bfr1,Bfr2,Bfr29,Bfr4,Bfr14,Bfr15,Bfr16,Bfr58,Bfr68,Bfr107,Bfr101,Bfr209,Bfr103],[2,25037080,1117084556,219049438,257462274,336054732,2357504,19205618,485943428,238458710,34187564,(-242971664),262177282,197034609]⟩,⟨[Bfr56,Bfr1,Bfr29,Bfr3,Bfr14,Bfr15,Bfr16,Bfr68,Bfr101,Bfr188,Bfr106,Bfr44,Bfr105,Bfr119],[10,125185400,235625208,1287311370,1680273660,11787520,96028090,546516262,96028090,213844694,1047434456,1069221970,237419734,302138325]⟩,⟨[Bfr56,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr68,Bfr99,Bfr101,Bfr209,Bfr108,Bfr109],[6,293171841,391738577,591103827,181282995,1008164196,7072512,57616854,287119348,162847045,350729970,195428019,(-25039780),(-75111240)]⟩,⟨[Bfr56,Bfr3,Bfr4,Bfr14,Bfr15,Bfr130,Bfr68,Bfr101,Bfr209,Bfr123,Bfr124,Bfr32,Bfr44,Bfr217],[6,591103827,181282995,1008164196,7072512,496968768,190316790,(-758441274),261472506,(-1566957008),25037080,554585622,195369294,1175215731]⟩,⟨[Bfr56,Bfr23,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr101,Bfr188,Bfr123,Bfr124,Bfr44,Bfr221],[30,160408386,1440009435,2955519135,906414975,5040820980,35362560,288084270,288084270,97685097,716536628,125185400,488420985,1074825192]⟩,⟨[Bfr56,Bfr2,Bfr29,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr98,Bfr68,Bfr99,Bfr101,Bfr209,Bfr134],[6,293171841,391738577,591103827,181282995,1008164196,7072512,57616854,50071460,287119348,162847045,350729970,195428019,25039780]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr4,Bfr20,Bfr15,Bfr224,Bfr6,Bfr58,Bfr67,Bfr44],[1,17503286,42438,36041824,127335125,32585844,353814866,171228522,20397019,10614011,257874,38286440,117365717]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr48,Bfr80,Bfr81,Bfr49,Bfr82],[1,17503286,20439457,159896971,159920969,171228522,10614011,257874,247709093,58683459,70872284,9039197,76572880]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr48,Bfr80,Bfr49,Bfr83,Bfr84],[1,17503286,20439457,159896971,159920969,171228522,10614011,257874,247709093,58683459,9039197,70872284,65171688]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr4,Bfr14,Bfr6,Bfr58,Bfr68,Bfr227,Bfr48,Bfr49,Bfr31],[1,17503286,56396405,89048685,70872284,171228522,10614011,257874,38244002,76572880,(-74024045),9039197,58683459]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr88,Bfr89,Bfr75],[1,17503286,32628282,159896971,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,35436142]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr89,Bfr90],[1,17503286,32628282,23852999,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,32585844]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr58,Bfr67,Bfr88,Bfr44],[1,17503286,20439457,76835862,147732144,12188825,333417847,171228522,10614011,257874,58683459,40794038,198953793]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr88,Bfr48,Bfr81,Bfr49,Bfr75],[2,35006572,40878914,319793942,319841938,342457044,21228022,515748,198954994,495418186,24377650,18078394,58683459]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr92,Bfr93,Bfr75],[1,17503286,32628282,159896971,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,35436142]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr93,Bfr90],[1,17503286,32628282,23852999,159920969,581126940,171228522,247709093,10614011,257874,136043972,12188825,32585844]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr58,Bfr67,Bfr92,Bfr44],[1,17503286,20439457,76835862,147732144,12188825,333417847,171228522,10614011,257874,58683459,40794038,198953793]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr14,Bfr6,Bfr58,Bfr68,Bfr94,Bfr95,Bfr48,Bfr81,Bfr49],[1,17503286,198140973,159920969,171228522,10614011,257874,38244002,58683459,76572880,209465091,70872284,9039197]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr96,Bfr228],[1,17503286,32628282,89024687,159920969,581126940,171228522,247709093,10614011,257874,70872284,65171688,12188825]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr4,Bfr20,Bfr15,Bfr87,Bfr6,Bfr58,Bfr67,Bfr229],[1,17503286,42438,56438843,127335125,32585844,450783564,171228522,117365717,10614011,257874,38286440,20397019]⟩,⟨[Bfr223,Bfr23,Bfr2,Bfr102,Bfr3,Bfr20,Bfr15,Bfr6,Bfr98,Bfr58,Bfr99,Bfr116,Bfr232,Bfr119],[3,625281757,889400385,71558997,479762907,1000253541,513685566,31842033,52509858,148695476,23852999,408131916,587816385,97757532]⟩,⟨[Bfr223,Bfr1,Bfr12,Bfr19,Bfr3,Bfr4,Bfr20,Bfr16,Bfr99,Bfr101,Bfr44,Bfr150,Bfr106,Bfr236],[1,17503286,30409727,67052854,127335125,32585844,333417847,10614011,9224143,38286440,117365717,41625041,39418434,171228522]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr4,Bfr64,Bfr16,Bfr99,Bfr101,Bfr188,Bfr44,Bfr106,Bfr11,Bfr237],[3,52509858,125887579,382005375,97757532,27117591,31842033,9984685,(-13474895),25666843,352097151,35005220,513685566,75270983]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr4,Bfr14,Bfr15,Bfr6,Bfr58,Bfr100,Bfr101,Bfr44,Bfr103],[10,175032860,5439576,559373234,880456458,320843244,1667089235,45195985,106140110,400488728,198954994,(-198954994),397897978,193939798]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr15,Bfr6,Bfr16,Bfr101,Bfr44,Bfr106,Bfr242,Bfr103],[4,70013144,81757828,639587884,639683876,666835694,18078394,18078394,24377650,24377650,990836372,47723804,519798238,129555743]⟩,⟨[Bfr223,Bfr1,Bfr12,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr101,Bfr44,Bfr150,Bfr106,Bfr25,Bfr119],[2,35006572,478919324,319793942,319841938,333417847,9039197,272087944,272087944,495418186,519798238,543660140,250859922,65171688]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr101,Bfr44,Bfr106,Bfr242,Bfr32,Bfr103],[4,70013144,81757828,639587884,639683876,666835694,18078394,24377650,24377650,990836372,47723804,519798238,18078394,129555743]⟩]
private theorem Bfrk11:FQ.allOk 13 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr15,Bfr130,Bfr58,Bfr101,Bfr44,Bfr32,Bfr243,Bfr119],[2,35006572,40878914,319793942,319841938,333417847,9039197,247710294,495936336,(-247710294),495418186,268938316,519798238,65171688]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr2,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr101,Bfr106,Bfr244,Bfr103],[2,35006572,40878914,50855626,42458446,185372780,134469158,333417847,9039197,21228022,21228022,41940296,152547552,69297470]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr101,Bfr44,Bfr106,Bfr117,Bfr118,Bfr244,Bfr119],[2,35006572,113249122,319841938,333417847,9039197,21228022,290166338,392145776,579816928,165665906,103272410,287016710,65171688]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr14,Bfr15,Bfr101,Bfr44,Bfr150,Bfr106,Bfr149,Bfr151,Bfr32,Bfr119],[6,105019716,1917220474,959525814,1000253541,27117591,816263832,1965173882,1559394714,1630980420,478919324,816263832,63684066,195515064]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr2,Bfr3,Bfr4,Bfr14,Bfr15,Bfr16,Bfr58,Bfr101,Bfr152,Bfr103],[2,35006572,651069122,355950730,347553550,32825228,287016710,333417847,9039197,21228022,568249912,(-283867082),305095104,221845022]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr101,Bfr188,Bfr44,Bfr150,Bfr106,Bfr119,Bfr33],[10,175032860,344670100,1599209690,1667089235,45195985,106140110,106140110,250859922,2477090930,341251892,1213141168,325858440,638577166]⟩,⟨[Bfr223,Bfr1,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr188,Bfr44,Bfr150,Bfr106,Bfr153,Bfr119,Bfr33],[10,175032860,238529990,1599209690,1667089235,45195985,106140110,272087944,2477090930,150199694,1085773036,106140110,325858440,489981012]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr2,Bfr4,Bfr14,Bfr15,Bfr16,Bfr58,Bfr68,Bfr107,Bfr101,Bfr209,Bfr103],[2,35006572,22848516,1103839500,319841938,333417847,9039197,21228022,633900368,319889934,32825228,(-316692310),337920332,254670250]⟩,⟨[Bfr223,Bfr1,Bfr3,Bfr14,Bfr15,Bfr16,Bfr68,Bfr99,Bfr101,Bfr44,Bfr150,Bfr106,Bfr119,Bfr248],[4,70013144,639683876,666835694,18078394,42456044,251392382,296993422,933436310,739443990,36156788,677867436,324973587,389260422]⟩,⟨[Bfr223,Bfr1,Bfr3,Bfr14,Bfr15,Bfr130,Bfr99,Bfr101,Bfr44,Bfr106,Bfr209,Bfr32,Bfr249,Bfr250],[12,210039432,1919051628,2000507082,54235182,124024250,639587884,1322603405,2972509116,83760786,472135997,251392382,866450397,782060256]⟩,⟨[Bfr223,Bfr1,Bfr12,Bfr19,Bfr3,Bfr14,Bfr15,Bfr16,Bfr101,Bfr188,Bfr44,Bfr106,Bfr119,Bfr196],[10,175032860,638577166,344670100,1599209690,1667089235,45195985,106140110,106140110,250859922,2477090930,1213141168,325858440,341251892]⟩,⟨[Bfr223,Bfr19,Bfr102,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr99,Bfr100,Bfr101,Bfr44,Bfr108,Bfr109],[6,277442001,35524214,738343907,169848221,2000507082,1027371132,63684066,96969899,25666843,229718640,704194302,(-35009276),(-105019716)]⟩,⟨[Bfr223,Bfr19,Bfr102,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr99,Bfr100,Bfr101,Bfr44,Bfr123,Bfr124],[6,277442001,35524214,738343907,169848221,2000507082,1027371132,63684066,96969899,25666843,229718640,704194302,(-2704),35006572]⟩,⟨[Bfr223,Bfr19,Bfr3,Bfr4,Bfr20,Bfr15,Bfr6,Bfr130,Bfr98,Bfr99,Bfr100,Bfr101,Bfr44,Bfr134],[6,277442001,738343907,169848221,2000507082,1027371132,99208280,35524214,70010440,96969899,25666843,229718640,704194302,35009276]⟩,⟨[Bfr223,Bfr23,Bfr19,Bfr3,Bfr4,Bfr14,Bfr6,Bfr98,Bfr58,Bfr101,Bfr48,Bfr133,Bfr49,Bfr103],[5,102197285,279686617,539705726,259899119,856142610,53070055,87516430,287760794,(-99477497),198948989,(-99477497),45195985,96969899]⟩,⟨[Bfr223,Bfr1,Bfr23,Bfr19,Bfr3,Bfr14,Bfr6,Bfr101,Bfr116,Bfr48,Bfr133,Bfr49,Bfr119,Bfr106],[3,52509858,61318371,219791794,479762907,513685566,31842033,148232797,259899119,(-296469197),148232797,27117591,97757532,295691972]⟩,⟨[Bfr223,Bfr23,Bfr19,Bfr3,Bfr4,Bfr14,Bfr6,Bfr101,Bfr116,Bfr48,Bfr133,Bfr49,Bfr108,Bfr109],[3,61318371,187205950,382005375,97757532,513685566,31842033,17889421,96969899,(-35782445),17889421,27117591,(-17504638),(-52509858)]⟩,⟨[Bfr223,Bfr19,Bfr3,Bfr4,Bfr14,Bfr6,Bfr68,Bfr101,Bfr48,Bfr133,Bfr49,Bfr123,Bfr124,Bfr252],[3,513767175,382005375,97757532,513685566,31842033,229591326,114859320,122505825,114859320,27117591,193938446,17503286,290909697]⟩,⟨[Bfr223,Bfr23,Bfr19,Bfr3,Bfr4,Bfr14,Bfr6,Bfr98,Bfr101,Bfr116,Bfr48,Bfr133,Bfr49,Bfr134],[3,61318371,187205950,382005375,97757532,513685566,31842033,35005220,17889421,96969899,(-35782445),17889421,27117591,17504638]⟩]
private theorem Bfrk12:FQ.allOk 13 Bfrc12=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem stableE32_0_63:EvenRules53 32 ⟨157439337,28708200,-185136344,60427665,39249377,-99676442,-56097491,9602809,12518540,87817156,0,150000500,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 0 ζ h.q.hc h.q.hv.1 h.bi h.so re yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 1 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay ezr erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 0 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 4 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 6 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 0 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 8 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 ut ez erz d2x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 10 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (1) with d3x0|d3x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 0 h.q.hv.1 h.q.hs re ie d3x0 d4x0 d5x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 1 ζ h.q.hc h.q.hi h.so re un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 2 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d2x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 1 h.q.hv.1 h.q.hv.2 hw d0x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 6 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg d1x0 d1x5 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 2 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 3 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hg hw d4x0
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 16 ζ h.q.hv.1 h.q.hv.2 h.bi h.so av ay cm hg ie lm la high.eq d0x0
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (12) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 17 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.pay.pole.1 ut yn cm hg la high.eq d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 18 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 19 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut yn ie high.eq high.w2 d0x1 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 21 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d0x1 d0x2 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (31) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d2x0 d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases step53 r (64) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 22 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d2x0 d2x1 d3x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d2x0 d2x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 24 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d2x0 d2x1 d4x0 d5x0 d6x0 d7x0
       ·rcases step53 k (63) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 25 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d2x0 d2x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 26 ζ h.bi h.pay.pole.1 ut ya high.eq d0x1 d0x2 d2x0 d2x1 d3x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 27 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn high.eq high.w2 d2x0 d2x1 d4x0 d4x1 d4x5
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 28 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm ie la high.eq d0x2 d2x1
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases step53 a (2) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 2 h.q.hi ay high.eq d0x1 d0x2 d1x0 d3x0 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d0x2 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 29 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq d0x1 d1x0 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 30 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d0x2 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk10 31 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay lm high.eq d0x1 d1x0 d2x0 d4x0 d5x0 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 1 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x1 d1x0 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 2 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x1 d1x0 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk2 0 h.q.he.2 h.bi d0x1 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d0x1 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0
       ·rcases step53 r (22) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie lm high.eq d0x1 d1x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 ay high.eq d0x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 5 h.q.he.1 ay high.eq d0x1 d2x0 d3x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 ie high.w2 d0x1 d4x0 d4x1
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (23) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 7 h.q.he.1 hg high.eq d0x1 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d2x0 d3x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 1 h.q.he.2 d6x0 d7x0
         ·rcases step53 w (46) with d8x0|d8x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 8 h.q.he.1 hg high.eq d0x1 d4x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk1 0 d6x0 d8x0 d9x0 d10x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 9 h.q.he.1 hg high.eq d0x1 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d7x0 d8x0 d10x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d2x0 d8x0 d9x0 d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d9x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d9x0 d11x0 d13x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hg ie hw high.eq d0x1 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 6 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d11x0 d12x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 3 ya d3x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0
     ·rcases step53 k (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 w (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·rcases step53 r (65) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d2x0 d2x1 d5x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 ie high.w2 d0x1 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases step53 k (21) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d0x1 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d5x0 d6x0
       ·rcases step53 r (22) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 3 h.q.hv.1 hg ie lm high.eq d0x1 d1x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 4 ay high.eq d0x1 d2x0 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 5 h.q.he.1 ay high.eq d0x1 d2x0 d3x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 ie high.w2 d0x1 d4x0 d4x1
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d1x0 d2x0 d4x0 d5x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 r (23) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 7 h.q.he.1 hg high.eq d0x1 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie lm high.w5 d2x0 d3x0 d5x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 1 h.q.he.2 d6x0 d7x0
         ·rcases step53 w (46) with d8x0|d8x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 8 h.q.he.1 hg high.eq d0x1 d4x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk1 0 d6x0 d8x0 d9x0 d10x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 9 h.q.he.1 hg high.eq d0x1 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d7x0 d8x0 d10x0
          ·rcases step53 k (22) with d9x0|d9x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d2x0 d8x0 d9x0 d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d0x1 d9x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 4 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d9x0 d11x0 d13x0
           ·rcases step53 r (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 10 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (12) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 2 h.q.he.2 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 5 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay hg ie hw high.eq d0x1 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 6 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d2x0 d5x0 d11x0 d12x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 3 ya d3x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d0x1 d2x0 d2x1
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 3 h.q.hv.1 ay ie lm high.eq d0x1 d3x0
     ·rcases step53 k (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d0x1 d2x0 d3x0 d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·rcases step53 w (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x1 d2x0 d2x1 d3x0 d5x0 d6x0
        ·rcases step53 r (65) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay high.eq high.w5 d2x0 d2x1 d5x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 6 ie high.w2 d0x1 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d0x1 d2x1
theorem stableE32_1_63:EvenRules53 32 ⟨319817940,159896971,-247709093,65171688,58683459,-20439507,-70872284,10614011,17503286,50,0,150000500,257874,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk9 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ut yn ezr erz hz.hw
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut ue yn hg hw d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk2 1 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 2 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 18 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk3 3 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 21 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 22 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 23 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut uv yn hg hw d5x0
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
  ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 25 ζ h.q.he.2 h.q.hv.1 h.q.ha h.bi un ut yn cm hg lm high.w2 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk0 4 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ay lm high.eq d0x0 d1x0 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 27 ζ h.q.hc h.q.hi h.bi h.so um ay lm high.eq high.w5 d0x0 d2x0 d3x0 d4x2
     ·rcases step53 k (21) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 28 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 11 high.eq d1x0 d2x0 d3x1 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut yn ay high.eq d0x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 30 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d1x0 d2x0 d5x0 d6x0
       ·rcases step53 w (43) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 31 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ya hg high.eq d0x0 d5x0 d6x0 d7x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay high.eq d2x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d2x0 d3x1 d3x2 d6x0 d7x0
     ·rcases step53 a (2) with d4x0|d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk6 4 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk7 0 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d3x2 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x0 d6x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay hg high.eq d3x2 d5x0
       ·rcases step53 p (53) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk1 1 h.q.hi d0x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d7x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk1 1 h.q.hi d0x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay high.w5 d0x0 d1x0 d2x0 d4x0 d5x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 12 h.q.he.1 ay high.eq d1x0 d2x0 d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay hg ie hw high.eq d3x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.bi h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d3x1 d4x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d5x0 d6x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk4 12 h.q.he.1 ay high.eq d1x0 d2x0 d3x1 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.pay.pole.1 ut ay hg ie hw high.eq d3x1 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 8 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.bi h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d3x1 d4x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d2x0 d5x0 d6x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 11 ζ h.q.hi h.q.ha h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 12 ζ h.q.hi h.q.ha h.bi h.so un ut yn lm la high.eq d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 13 ζ h.q.hi h.bi h.so un ut yn ya cm lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 14 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 16 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (32) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk5 6 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 17 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 18 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsStableE3263
