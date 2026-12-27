import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsBranchE128Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17638632 (.sub (.v 0) (.v 1))) (.mul 2515766 (.v 1))) (.mul (-30528739) (.v 2))) (.mul 8939157 (.v 3))) (.mul 6325813 (.sub (.v 4) (.v 5)))) (.mul (-2047446) (.v 6))) (.mul (-8699225) (.sub (.v 7) (.v 5)))) (.mul 1186881 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2111747 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr5:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr11:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr14:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr16:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def fr18:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr19:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr20:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr21:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr22:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr23:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr24:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr25:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr26:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr27:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr29:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr30:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr32:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr33:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr35:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr36:FQ.R:=.le (.k 128) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr39:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17638632 (.sub (.v 0) (.v 1))) (.mul 2515766 (.v 1))) (.mul (-30528739) (.v 2))) (.mul 8939157 (.v 3))) (.mul 6325813 (.sub (.v 4) (.v 5)))) (.mul (-2047446) (.v 6))) (.mul (-8699225) (.sub (.v 7) (.v 5)))) (.mul 1186881 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2111747 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 14939 (.v 12))) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr41:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr42:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.neg (.k 1)))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def fr46:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def fr47:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def fr50:FQ.R:=.le (.mul 128 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr51:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr52:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr54:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr55:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr56:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr57:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 0))
private noncomputable def fr58:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def fr59:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def fr60:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 0))
private noncomputable def fr61:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr62:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr63:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr64:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr65:FQ.R:=.le (.mul 128 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr66:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr67:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr68:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr69:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr70:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def fr71:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr73:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 128 (.k 0))
private noncomputable def fr74:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr75:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr76:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr80:FQ.R:=.le (.mul 128 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr81:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def fr82:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr84:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr85:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr86:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr87:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr89:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr90:FQ.R:=.le (.sub (.v 12) (.k 128)) (.v 11)
private noncomputable def fr91:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr92:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr93:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr94:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr95:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr96:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr97:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 2))
private noncomputable def fr98:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 50))
private noncomputable def fr99:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr100:FQ.R:=.le (.v 4) (.k 102)
private noncomputable def fr101:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr102:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr103:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr104:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 1))
private noncomputable def fr106:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fr107:FQ.R:=.eq (.v 12) (.k 128)
private noncomputable def fr108:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr109:FQ.R:=.le (.mul 128 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr110:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr111:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr112:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr113:FQ.R:=.le (.v 3) (.k 76)
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 2))
private noncomputable def fr115:FQ.R:=.le (.add (.k 76) (.k 1)) (.v 3)
private noncomputable def fr116:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr117:FQ.R:=.eq (.v 12) (.mul 2 (.k 128))
private noncomputable def fr118:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr119:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr120:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr121:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 128 (.k 2))
private noncomputable def fr123:FQ.R:=.eq (.v 7) (.mul 3 (.k 128))
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.k 128)) (.v 7)
private noncomputable def fr125:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr126:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr127:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr128:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr129:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr130:FQ.R:=.eq (.v 5) (.mul 3 (.k 128))
private noncomputable def fr131:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 127))
private noncomputable def fr132:FQ.R:=.eq (.v 12) (.mul 3 (.k 128))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr135:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fr136:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 7))
private noncomputable def fr137:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fr138:FQ.R:=.le (.mul 128 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr139:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr140:FQ.R:=.le (.v 3) (.k 255)
private noncomputable def fr141:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 3)
private noncomputable def fr142:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr143:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr144:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr145:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr146:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr147:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def fr149:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def fr150:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr151:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr152:FQ.R:=.eq (.v 7) (.k 128)
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr154:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr155:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr156:FQ.R:=.le (.v 7) (.k 2)
private noncomputable def fr157:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr159:FQ.R:=.le (.v 8) (.k 2)
private noncomputable def fr160:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fr161:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr162:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def fr163:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr164:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr165:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr166:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr167:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr168:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr169:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def fr170:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def fr171:FQ.R:=.le (.k 128) (.v 9)
private noncomputable def fr172:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def fr173:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.k 0)
private noncomputable def fr174:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def fr175:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr177:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def fr178:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr179:FQ.R:=.le (.v 4) (.add (.k 1) (.sub (.v 4) (.v 5)))
private noncomputable def fr180:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr181:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 1)) (.v 3)) (.k 1)) (.v 2)) (.v 4)) (.k 0)
private noncomputable def fr182:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 1))
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 128 (.k 2))
private noncomputable def fr184:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr185:FQ.R:=.le (.v 3) (.k 85)
private noncomputable def fr186:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr187:FQ.R:=.le (.v 3) (.k 173)
private noncomputable def fr188:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr190:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr191:FQ.R:=.eq (.v 5) (.k 128)
private noncomputable def fr192:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 4)
private noncomputable def fr193:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 43))
private noncomputable def fr194:FQ.R:=.le (.v 3) (.k 174)
private noncomputable def fr195:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr196:FQ.R:=.le (.v 7) (.k 174)
private noncomputable def fr197:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 4)
private noncomputable def fr198:FQ.R:=.le (.v 2) (.k 89)
private noncomputable def fr199:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 0)
private noncomputable def fr200:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 44))
private noncomputable def fr201:FQ.R:=.eq (.v 9) (.k 128)
private noncomputable def fr202:FQ.R:=.le (.add (.k 174) (.k 1)) (.v 6)
private noncomputable def fr203:FQ.R:=.le (.v 3) (.k 86)
private noncomputable def fr204:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr205:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 4))
private noncomputable def fr206:FQ.R:=.le (.v 2) (.k 86)
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr208:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr209:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr210:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr211:FQ.R:=.le (.sub (.v 7) (.v 8)) (.v 7)
private noncomputable def fr212:FQ.R:=.eq (.v 9) (.mul 3 (.k 128))
private noncomputable def fr213:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 7) (.v 8))
private noncomputable def fr214:FQ.R:=.le (.v 7) (.k 513)
private noncomputable def fr215:FQ.R:=.eq (.v 6) (.mul 3 (.k 128))
private noncomputable def fr216:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 4)
private noncomputable def fr217:FQ.R:=.le (.v 2) (.k 257)
private noncomputable def fr218:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 0)
private noncomputable def fr219:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 128))
private noncomputable def fr220:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr221:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr222:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 51))
private noncomputable def fr223:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr224:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr225:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr226:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 128))
private noncomputable def fr227:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 416319886 (.sub (.v 0) (.v 1))) (.mul 418543060 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 208928175 (.v 3))) (.mul 153282740 (.sub (.v 4) (.v 5)))) (.mul (-288571289) (.v 6))) (.mul (-207391461) (.sub (.v 7) (.v 5)))) (.mul 8644779 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 52572607 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr228:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr229:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr230:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr231:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr232:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr233:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr234:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 416319886 (.sub (.v 0) (.v 1))) (.mul 418543060 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 208928175 (.v 3))) (.mul 153282740 (.sub (.v 4) (.v 5)))) (.mul (-288571289) (.v 6))) (.mul (-207391461) (.sub (.v 7) (.v 5)))) (.mul 8644779 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 52572607 (.v 11))) (.mul 351316157 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr235:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr236:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 51))
private noncomputable def fr237:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr238:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr239:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fr240:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def fr241:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fr242:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr243:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr244:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr246:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr247:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr248:FQ.R:=.le (.v 2) (.k 106)
private noncomputable def fr249:FQ.R:=.le (.v 7) (.k 173)
private noncomputable def fr250:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 7)
private noncomputable def fr251:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr252:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 420393783 (.sub (.v 0) (.v 1))) (.mul 429013406 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 210455547 (.v 3))) (.mul 159160025 (.sub (.v 4) (.v 5)))) (.mul (-291614635) (.v 6))) (.mul (-209937986) (.sub (.v 7) (.v 5)))) (.mul 5889071 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 49984950 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr253:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 420393783 (.sub (.v 0) (.v 1))) (.mul 429013406 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 210455547 (.v 3))) (.mul 159160025 (.sub (.v 4) (.v 5)))) (.mul (-291614635) (.v 6))) (.mul (-209937986) (.sub (.v 7) (.v 5)))) (.mul 5889071 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 49984950 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 184083 (.v 12))) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr255:FQ.R:=.le (.mul 128 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr256:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr257:FQ.R:=.le (.v 5) (.v 4)
private noncomputable def fr258:FQ.R:=.le (.mul 128 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr259:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr260:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def fr261:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 7)
private noncomputable def fr262:FQ.R:=.le (.v 4) (.k 3)
private noncomputable def fr263:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fr264:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr265:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr266:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr267:FQ.R:=.eq (.v 8) (.mul 3 (.k 128))
private noncomputable def fr268:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr269:FQ.R:=.le (.mul 128 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr270:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr271:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fr272:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fr273:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr274:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 0))) (.v 2))
private noncomputable def fr275:FQ.R:=.eq (.v 4) (.mul 3 (.k 128))
private noncomputable def fr276:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr277:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 128))
private noncomputable def fr278:FQ.R:=.le (.v 7) (.k 514)
private noncomputable def fr279:FQ.R:=.le (.add (.k 514) (.k 1)) (.v 7)
private noncomputable def fr280:FQ.R:=.le (.v 6) (.k 513)
private noncomputable def fr281:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 7))
private noncomputable def fr282:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr283:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr284:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr285:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr286:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr287:FQ.R:=.le (.v 7) (.k 515)
private noncomputable def fr288:FQ.R:=.le (.add (.k 515) (.k 1)) (.v 7)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr102,fr103],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr110,fr103,fr111],[1,1,1]⟩,⟨[fr146,fr147,fr148],[1,1,1]⟩,⟨[fr146,fr199,fr200],[1,1,1]⟩,⟨[fr146,fr218,fr219],[1,1,1]⟩,⟨[fr146,fr263,fr264],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr71,fr72,fr73,fr17,fr74],[2,1,1,3,2]⟩,⟨[fr68,fr5,fr18,fr163,fr55],[3,2,1,1,2]⟩]
private theorem frk2:FQ.allOk 4 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr44,fr62,fr63,fr64,fr65],[2,2,2,2,1]⟩,⟨[fr62,fr63,fr64,fr76,fr65],[2,2,2,(-2),1]⟩,⟨[fr62,fr63,fr81,fr76,fr65],[2,2,2,(-2),1]⟩,⟨[fr71,fr231,fr232,fr233,fr74],[1,2,2,1,1]⟩,⟨[fr44,fr62,fr63,fr18,fr65],[2,2,2,2,1]⟩,⟨[fr71,fr274,fr275,fr276,fr102,fr277],[5,1,(-4),3,3,6]⟩,⟨[fr2,fr3,fr44,fr282,fr216,fr140],[7,3,1,1,1,2]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr44,fr45,fr46,fr47,fr48,fr49,fr50],[12,2,12,12,10,22,7]⟩,⟨[fr68,fr44,fr62,fr4,fr129,fr130,fr131],[5,3,3,3,1,(-4),6]⟩,⟨[fr68,fr4,fr143,fr129,fr52,fr144,fr145],[7,6,8,2,3,3,12]⟩,⟨[fr2,fr143,fr186,fr181,fr147,fr187,fr183],[2,4,(-2),2,2,2,1]⟩,⟨[fr68,fr44,fr62,fr190,fr191,fr192,fr193],[2,5,5,1,4,5,4]⟩,⟨[fr2,fr143,fr186,fr181,fr147,fr194,fr183],[2,4,(-2),2,2,2,1]⟩,⟨[fr44,fr62,fr165,fr190,fr191,fr197,fr198],[5,3,2,1,4,5,4]⟩,⟨[fr71,fr143,fr186,fr221,fr72,fr183,fr222],[5,6,(-3),(-3),1,1,5]⟩,⟨[fr68,fr15,fr224,fr151,fr76,fr225],[2,1,1,1,(-3),1]⟩,⟨[fr44,fr242,fr243,fr191,fr244,fr245,fr246],[4,2,1,2,1,2,3]⟩,⟨[fr165,fr224,fr168,fr76,fr225],[1,1,1,(-5),1]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr48,fr2,fr3,fr44,fr56,fr57,fr58,fr59],[2,7,3,1,1,1,3,2]⟩,⟨[fr44,fr62,fr164,fr165,fr166,fr167,fr168,fr169],[6,4,2,2,2,3,3,3]⟩,⟨[fr44,fr62,fr47,fr175,fr176,fr177,fr145,fr178],[10,4,6,2,2,8,10,5]⟩,⟨[fr2,fr179,fr164,fr180,fr181,fr182,fr147,fr183],[4,2,4,(-2),4,2,6,3]⟩,⟨[fr44,fr62,fr47,fr175,fr177,fr206,fr207,fr178],[10,4,6,2,8,10,2,5]⟩,⟨[fr44,fr62,fr165,fr166,fr167,fr215,fr216,fr217],[3,2,1,1,3,2,3,3]⟩,⟨[fr68,fr62,fr167,fr224,fr76,fr225,fr215,fr226],[3,1,(-1),1,(-5),(-1),(-2),3]⟩,⟨[fr44,fr62,fr47,fr175,fr178,fr177,fr247,fr248],[10,4,6,2,5,8,2,10]⟩,⟨[fr2,fr3,fr44,fr56,fr257,fr99,fr14,fr258],[14,4,2,2,2,2,6,1]⟩,⟨[fr44,fr165,fr166,fr167,fr48,fr168],[3,3,1,2,1,2]⟩,⟨[fr68,fr44,fr62,fr284,fr285,fr215,fr286,fr226],[5,3,3,3,1,(-4),3,6]⟩,⟨[fr68,fr62,fr167,fr224,fr215,fr76,fr225,fr226],[3,1,(-1),1,(-2),(-5),(-1),3]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr3,fr33,fr44,fr119,fr120,fr121,fr122,fr123],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr3,fr33,fr44,fr119,fr120,fr121,fr122,fr124],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr15,fr149,fr150,fr52,fr144,fr151,fr152,fr153,fr154],[8,6,3,4,1,3,6,9,6]⟩,⟨[fr44,fr149,fr165,fr210,fr150,fr168,fr154],[3,1,3,1,2,2,1]⟩,⟨[fr44,fr62,fr149,fr165,fr210,fr150,fr123,fr216,fr283],[3,2,3,1,1,6,8,6,3]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr48,fr2,fr3,fr94,fr44,fr56,fr95,fr96,fr97,fr98],[5,7,3,3,1,1,6,(-3),1,5]⟩,⟨[fr2,fr94,fr44,fr56,fr95,fr99,fr96,fr97,fr100,fr101],[7,3,1,1,6,3,(-3),1,8,3]⟩,⟨[fr48,fr15,fr2,fr44,fr56,fr95,fr96,fr155,fr156,fr97],[10,1,7,3,3,8,(-4),5,1,3]⟩,⟨[fr2,fr3,fr44,fr56,fr95,fr99,fr96,fr173,fr185,fr97],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[fr2,fr3,fr44,fr56,fr95,fr99,fr96,fr173,fr203,fr97],[14,4,2,2,4,2,(-2),2,2,1]⟩,⟨[fr2,fr44,fr56,fr96,fr267,fr268,fr54,fr269,fr270,fr271],[20,8,8,14,28,36,14,11,12,38]⟩,⟨[fr48,fr2,fr44,fr56,fr96,fr267,fr273,fr155,fr102,fr271],[2,11,3,3,(-2),(-4),1,1,7,6]⟩,⟨[fr48,fr2,fr44,fr56,fr96,fr267,fr155,fr256,fr280,fr281],[4,2,1,1,(-2),(-4),2,1,1,1]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr2,fr3,fr44,fr56,fr170,fr171,fr99,fr172,fr173,fr174,fr97],[21,4,3,3,1,8,5,(-4),5,1,3]⟩,⟨[fr2,fr44,fr56,fr170,fr99,fr172,fr201,fr202,fr203,fr204,fr205],[7,1,1,3,3,3,6,4,2,3,3]⟩,⟨[fr2,fr3,fr44,fr56,fr211,fr99,fr172,fr173,fr212,fr213,fr140],[21,8,3,3,1,1,(-2),1,(-4),1,6]⟩]
private theorem frk8:FQ.allOk 10 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11],[3,6335241,6697827,21587653,10517621,27730216,17638382,3560643,6141813,525,8459293,15007121286]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr12,fr13,fr7,fr8,fr10,fr14],[1,2111747,57692691,25682520,12749454,15122866,5002373587,175,1186881,2047446,(-6423641),27730216]⟩,⟨[fr0,fr1,fr15,fr5,fr12,fr16,fr13,fr7,fr10,fr17,fr18,fr19],[1,2111747,2515766,15122866,5002373587,2047446,175,1186881,8699225,17638382,30528739,4420858]⟩,⟨[fr0,fr1,fr15,fr5,fr12,fr13,fr20,fr21,fr10,fr22,fr18,fr23,fr24],[1,2111747,468320,15122866,5002373587,175,15590936,2047446,(-24530093),15590936,26433847,28808460,14404055]⟩,⟨[fr0,fr1,fr5,fr6,fr12,fr13,fr20,fr8,fr10,fr22,fr17,fr18,fr25],[1,2111747,12841260,2281606,5002373587,175,45903,2047446,6325813,45903,10747661,19354869,1140978]⟩,⟨[fr0,fr1,fr15,fr5,fr12,fr7,fr10,fr22,fr26,fr27,fr28,fr29,fr30],[1,2111747,2515766,15122866,5002373762,1186881,(-26577539),17638382,30528739,17638382,350,2047446,32903352]⟩,⟨[fr0,fr1,fr3,fr5,fr6,fr12,fr13,fr7,fr20,fr8,fr10,fr31,fr32],[2,4223494,12903246,19230897,11014835,10004747174,350,141503,2232259,4094892,23384155,19232799,10732529]⟩,⟨[fr0,fr1,fr33,fr2,fr3,fr5,fr34,fr13,fr7,fr20,fr21,fr35,fr36],[2,4223494,26435048,30247634,30245232,30245732,20009494348,10004747524,350,2373412,30529940,2373412,8939157]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr34,fr13,fr7,fr8,fr37,fr38],[6,12670482,34429846,64210548,55460432,35276764,60028483044,30014242572,7121286,12284676,21036292,18977439]⟩,⟨[fr227,fr1,fr15,fr2,fr44,fr6,fr34,fr7,fr20,fr21,fr35,fr10,fr11],[1,52572607,250,224421930,39042987,36819813,36819163,325,8644454,288571289,8644454,(-135288549),5017289558]⟩,⟨[fr227,fr1,fr15,fr2,fr44,fr12,fr34,fr7,fr9,fr37,fr10,fr228],[1,52572607,342680260,77142678,2223174,5017289558,613961741,8644779,288571289,73639626,(-135288549),416319636]⟩,⟨[fr227,fr1,fr2,fr44,fr12,fr34,fr20,fr8,fr21,fr229,fr22,fr230,fr79],[1,52572607,738505519,2223174,5017289558,36819163,8644779,135288549,334035481,217572954,8644779,143933578,180752741]⟩,⟨[fr227,fr1,fr40,fr15,fr2,fr44,fr6,fr12,fr34,fr20,fr21,fr22,fr61],[1,52572607,135288549,8645029,97776860,111009651,108786477,5017289558,36819163,8644779,81315426,8644779,71967314]⟩,⟨[fr227,fr1,fr15,fr44,fr6,fr12,fr34,fr20,fr8,fr35,fr10,fr61,fr184],[6,315435642,705442796,586978570,573639526,30103737348,220914978,388499619,705441296,388499619,(-106289998),1025986438,336630945]⟩,⟨[fr227,fr1,fr40,fr15,fr2,fr44,fr6,fr12,fr34,fr10,fr61,fr189],[1,52572607,203906798,250,55092948,140996386,138773212,5017289558,36819163,68618249,84664491,8644779]⟩,⟨[fr227,fr1,fr33,fr15,fr2,fr44,fr6,fr34,fr13,fr20,fr21,fr35,fr36],[2,105145214,2600,500,448843860,78084674,73638326,20142796558,10034579116,17289558,577145178,17289558,135289849]⟩,⟨[fr227,fr1,fr40,fr2,fr44,fr6,fr34,fr13,fr7,fr8,fr37,fr38],[1,52572607,203907048,139757189,140996386,138773212,10071398279,5017289558,8644779,84664241,84664491,76641370]⟩,⟨[fr252,fr1,fr15,fr2,fr44,fr6,fr34,fr7,fr20,fr21,fr35,fr10,fr11],[4,199939800,1000,956924976,190480366,156001874,155999276,1299,23554985,1166458540,23554985,(-529818440),20047112568]⟩,⟨[fr252,fr1,fr15,fr2,fr44,fr12,fr34,fr7,fr9,fr37,fr10,fr228],[1,49984950,342392846,83229370,8619623,5011778142,622229089,5889071,291614635,78000937,(-132454610),420393533]⟩,⟨[fr252,fr1,fr2,fr44,fr12,fr34,fr20,fr8,fr21,fr229,fr22,fr230,fr79],[1,49984950,738151496,8619623,5011778142,38999819,5889071,132454610,336503775,216344618,5889071,138343931,177343750]⟩,⟨[fr252,fr1,fr40,fr15,fr2,fr44,fr6,fr12,fr34,fr20,fr21,fr22,fr61],[1,49984950,132454610,5889321,112664406,116791932,108172309,5011778142,38999819,5889071,89987535,5889071,69172490]⟩,⟨[fr252,fr1,fr15,fr44,fr6,fr12,fr34,fr20,fr8,fr35,fr10,fr61,fr184],[12,599819400,1375995104,1259437150,1156001674,60141337704,467997828,788358687,1375992104,788358687,(-213463216),2123383516,717689835]⟩,⟨[fr252,fr1,fr40,fr15,fr2,fr44,fr6,fr12,fr34,fr10,fr61,fr189],[3,149954850,606784255,750,181574432,446252402,420393533,15035334426,116999457,209420425,268059650,17667213]⟩,⟨[fr252,fr1,fr33,fr15,fr2,fr44,fr6,fr34,fr13,fr20,fr21,fr35,fr36],[2,99969900,2598,500,478462488,95238884,77999638,20125112206,10023556284,11778142,583231868,11778142,132455909]⟩,⟨[fr252,fr1,fr40,fr2,fr44,fr6,fr34,fr13,fr7,fr8,fr37,fr38],[6,299909700,1213570010,899266664,892504804,840787066,60375336618,30070668852,35334426,536117800,536119300,477480075]⟩]
private theorem frk9:FQ.allOk 12 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr39,fr1,fr40,fr3,fr41,fr5,fr6,fr34,fr13,fr7,fr42,fr18,fr43],[2,4223494,4094792,25498408,21036292,25498908,4746824,20009494348,10004747524,2373762,29878,16571774,6325813]⟩,⟨[fr39,fr1,fr15,fr6,fr16,fr34,fr13,fr7,fr42,fr51,fr18,fr17,fr52],[1,2111747,97791,4420808,2047396,10004747174,5002373762,1186881,14939,4278417,12845507,97541,10702058]⟩,⟨[fr39,fr1,fr5,fr16,fr34,fr13,fr7,fr42,fr53,fr18,fr54,fr17,fr55],[1,2111747,21917049,6325813,10004747174,5002373762,1186881,14939,4278417,26250322,8699225,8939157,6794183]⟩,⟨[fr39,fr1,fr2,fr3,fr5,fr6,fr34,fr13,fr7,fr42,fr53,fr60,fr61],[6,12670482,13393554,46707016,55460432,35276764,60028483044,30014242572,7121286,89634,8751916,8459293,21036292]⟩,⟨[fr39,fr1,fr40,fr15,fr5,fr12,fr7,fr42,fr26,fr66,fr67,fr28,fr68],[1,2111747,2047396,2515766,15122866,5002373762,1186881,14939,30528739,6325813,8699225,350,8459293]⟩,⟨[fr39,fr1,fr40,fr15,fr5,fr12,fr7,fr42,fr26,fr66,fr28,fr69,fr70],[1,2111747,2047396,2515766,15122866,5002373762,1186881,14939,30528739,6325813,350,8699225,8939157]⟩,⟨[fr39,fr1,fr3,fr5,fr6,fr12,fr7,fr42,fr53,fr75,fr26,fr28,fr61],[1,2111747,10604267,6423641,8699225,5002373762,1186881,14939,4278417,8459293,(-19150845),350,6325813]⟩,⟨[fr39,fr1,fr40,fr15,fr5,fr34,fr13,fr77,fr7,fr42,fr78,fr79,fr60],[2,4223494,8841616,5031532,30245732,20070551826,10004747524,61057478,2373762,29878,35276764,4746824,8699225]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr34,fr13,fr77,fr7,fr42,fr51,fr79,fr80],[2,4223494,8841616,30245232,30245732,20040306594,10004747524,30812246,2373762,29878,35276764,4746824,8939157]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr6,fr34,fr13,fr7,fr42,fr51,fr78,fr18],[1,2111747,2047396,8556871,12749454,2373412,10004747174,5002373762,1186881,14939,6325813,4192333,12478220]⟩,⟨[fr39,fr1,fr40,fr15,fr5,fr12,fr7,fr42,fr78,fr26,fr67,fr28,fr60],[2,4223494,4094792,5031532,30245732,10004747524,2373762,29878,21036292,61057478,4746824,700,6325813]⟩,⟨[fr39,fr1,fr40,fr15,fr5,fr34,fr13,fr77,fr7,fr42,fr82,fr83,fr60],[2,4223494,8841616,5031532,30245732,20070551826,10004747524,61057478,2373762,29878,35276764,4746824,8699225]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr34,fr13,fr77,fr7,fr42,fr51,fr83,fr80],[2,4223494,8841616,30245232,30245732,20040306594,10004747524,30812246,2373762,29878,35276764,4746824,8939157]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr6,fr34,fr13,fr7,fr42,fr51,fr82,fr18],[1,2111747,2047396,8556871,12749454,2373412,10004747174,5002373762,1186881,14939,6325813,4192333,12478220]⟩,⟨[fr39,fr1,fr15,fr5,fr12,fr7,fr42,fr53,fr84,fr85,fr26,fr67,fr28],[1,2111747,6794183,15122866,5002373762,1186881,14939,4278417,6325813,8459293,26250322,8699225,350]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr34,fr13,fr77,fr7,fr42,fr51,fr86,fr87],[1,2111747,4420808,6183459,15122866,10029092454,5002373762,24345280,1186881,14939,8699225,8939157,2373412]⟩,⟨[fr39,fr1,fr3,fr5,fr6,fr34,fr13,fr77,fr7,fr42,fr53,fr51,fr88],[2,4223494,21208534,21306575,8939157,20013489123,10004747524,3994775,2373762,29878,97541,8459293,4192333]⟩,⟨[fr39,fr3,fr5,fr6,fr89,fr7,fr90,fr42,fr53,fr91,fr92,fr93,fr18,fr11],[12,131295683,115263851,41059343,1400,14242572,25340964,8452392,9117766,21110919,12575599,50755758,11390251,60028485144]⟩,⟨[fr39,fr1,fr2,fr3,fr6,fr12,fr13,fr7,fr42,fr53,fr92,fr104,fr93,fr105],[2,4223494,64387566,34055816,13246460,10004747174,350,2373762,17029150,4404844,8499636,21461888,(-8499636),12806939]⟩,⟨[fr39,fr1,fr40,fr5,fr6,fr12,fr13,fr7,fr93,fr18,fr106,fr107,fr108,fr109],[2,4223494,4094792,27729966,2515766,10004747174,350,2373762,27729466,50994414,53227874,55429054,27729466,6423391]⟩,⟨[fr39,fr1,fr40,fr2,fr3,fr5,fr6,fr12,fr13,fr42,fr93,fr112,fr25,fr113],[1,2111747,2047396,57105723,27534310,97828,15025038,5002373587,175,12666565,(-6325813),6325813,1186881,21110919]⟩,⟨[fr39,fr1,fr40,fr5,fr6,fr12,fr13,fr20,fr93,fr18,fr114,fr107,fr25,fr115],[4,8446988,8189584,55459932,5031532,20009494348,700,2231058,2231058,101988828,13767155,4402360,2516466,53227874]⟩,⟨[fr39,fr1,fr40,fr15,fr2,fr44,fr6,fr12,fr13,fr20,fr42,fr93,fr114,fr116],[2,4223494,69904996,2374262,37655028,2658670,32904402,10004747174,350,2373762,61092558,(-30531340),23965245,32905102]⟩,⟨[fr39,fr2,fr3,fr6,fr12,fr13,fr7,fr53,fr92,fr104,fr93,fr114,fr117,fr118],[2,64387566,34055816,13246460,10004747174,350,2373762,4404844,8499636,21461888,(-8499636),12806939,(-21252644),(-4223494)]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr12,fr13,fr7,fr93,fr125,fr18,fr126,fr127,fr107],[2,4223494,17435988,3562840,30245732,10004747174,350,2373762,13341196,8594372,23117150,13341196,8939157,26652514]⟩,⟨[fr39,fr3,fr5,fr6,fr12,fr13,fr7,fr92,fr93,fr18,fr126,fr128,fr117,fr118],[6,49574570,47075766,9973512,30014241522,1050,7121286,16843959,4266960,20810868,15593807,5517112,(-4226196),(-12670482)]⟩,⟨[fr39,fr2,fr5,fr12,fr13,fr7,fr53,fr91,fr92,fr125,fr132,fr133,fr134,fr135],[6,116344662,37102254,30014241522,1050,7121286,90735696,8939157,26817471,25377879,(-44293250),4223494,67263444,133699266]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr7,fr53,fr92,fr93,fr132,fr133,fr136],[30,193185522,317680248,193156992,134311236,150071207610,5250,35606430,1686996,63108876,(-63108876),(-168900862),21117470,63332757]⟩,⟨[fr39,fr40,fr15,fr5,fr12,fr13,fr20,fr93,fr18,fr132,fr133,fr24,fr137,fr138],[6,12284376,15094596,90737196,30014241522,1050,105830292,105830292,183172434,203123962,4223494,98709006,197420112,26817471]⟩,⟨[fr39,fr40,fr2,fr3,fr5,fr6,fr12,fr13,fr139,fr93,fr132,fr133,fr25,fr140],[3,6142188,171317169,82602930,293484,45075114,15007120761,525,18977439,(-18977439),(-42223189),2111747,22538082,63332757]⟩,⟨[fr39,fr3,fr5,fr12,fr13,fr93,fr18,fr126,fr128,fr132,fr133,fr134,fr25,fr141],[6,2588636,90737196,30014241522,1050,26097675,171742182,17256059,8841616,43658728,4223494,11857203,7121286,53634942]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr13,fr7,fr90,fr92,fr93,fr18,fr126,fr142],[2,5517112,12846782,15691922,3324504,10004747174,350,2373762,2814762,5614653,1422320,12454068,7036973,1408732]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr39,fr1,fr15,fr12,fr13,fr93,fr18,fr157,fr52,fr107,fr158,fr159,fr25,fr127],[6,12670482,229255616,30014241522,1050,105830292,244884346,61711912,90737196,211570950,197420112,105830292,7121286,26817471]⟩,⟨[fr39,fr1,fr40,fr15,fr2,fr44,fr6,fr12,fr13,fr20,fr42,fr93,fr116,fr114],[2,4223494,69904996,2374262,37655028,2658670,32904402,10004747174,350,2373762,61092558,(-30531340),32905102,23965245]⟩,⟨[fr39,fr1,fr15,fr12,fr13,fr20,fr91,fr93,fr18,fr157,fr52,fr107,fr160,fr127],[6,12670482,20867720,30014241522,1050,7121286,32903352,105830292,190045426,6872992,90737196,79957542,1050,26817471]⟩,⟨[fr39,fr40,fr6,fr12,fr13,fr7,fr91,fr92,fr93,fr18,fr157,fr52,fr117,fr118],[4,9535777,13685981,20009494348,700,4747524,7036973,4192333,16918586,54793533,4191833,38420817,(-2817464),(-8446988)]⟩,⟨[fr39,fr40,fr12,fr13,fr7,fr91,fr92,fr93,fr18,fr157,fr52,fr132,fr133,fr161],[24,98272605,120056966088,4200,28485144,42221838,107269884,101511516,369819141,66208941,148409016,(-10808),16893976,82115886]⟩,⟨[fr39,fr40,fr6,fr12,fr13,fr7,fr91,fr93,fr18,fr157,fr52,fr132,fr133,fr162],[24,44637663,107269884,120056966088,4200,28485144,42221838,101511516,316184199,12573999,255678900,(-10808),16893976,25153998]⟩,⟨[fr39,fr40,fr6,fr12,fr13,fr7,fr90,fr91,fr92,fr93,fr18,fr157,fr52,fr142],[4,9535777,13685981,20009494348,700,4747524,5629524,7036973,4192333,16918586,54793533,4191833,38420817,2817464]⟩,⟨[fr39,fr1,fr5,fr12,fr13,fr20,fr53,fr91,fr93,fr18,fr158,fr107,fr184,fr127],[4,8446988,60491464,20009494348,700,20495945,39994519,16685861,70553528,82120437,31498242,74303856,15748421,17878314]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr139,fr53,fr93,fr188,fr18,fr107,fr189,fr127],[2,4223494,20998828,30245732,10004747174,350,1282516,10528920,(-1282516),7311856,29529730,26652514,3656278,8939157]⟩,⟨[fr39,fr1,fr5,fr12,fr13,fr20,fr53,fr93,fr188,fr18,fr107,fr195,fr196,fr127],[14,29564458,211720124,70033230218,2450,16616334,133981486,16616334,33840442,293420860,168385290,94964146,61118804,62574099]⟩,⟨[fr39,fr1,fr2,fr3,fr44,fr6,fr12,fr13,fr20,fr42,fr53,fr93,fr208,fr114],[2,4223494,133996072,34625632,2658670,32904402,10004747174,350,2373762,61092558,28810310,(-30531340),32905102,23965245]⟩,⟨[fr39,fr1,fr3,fr5,fr12,fr13,fr20,fr53,fr93,fr188,fr18,fr107,fr209,fr127],[10,21117470,61118804,151228660,50023735870,1750,11868810,78238546,11868810,32903002,165930040,155200238,32906502,44695785]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr20,fr53,fr91,fr93,fr208,fr117,fr118],[2,11511177,23978547,21306575,8939157,10004747174,350,2373762,12833480,7988415,17399150,8939857,(-1408732),(-4223494)]⟩,⟨[fr39,fr5,fr6,fr12,fr13,fr139,fr53,fr93,fr18,fr208,fr132,fr133,fr25,fr214],[6,63919725,26817471,30014241522,1050,88779600,38540346,(-139604322),37362204,50824722,(-287745266),4223494,95900886,215806923]⟩,⟨[fr39,fr3,fr5,fr6,fr12,fr13,fr20,fr53,fr93,fr188,fr18,fr132,fr133,fr220],[30,156538941,319598625,134087355,150071207610,5250,35606430,127445754,35606430,18256593,95528055,101556122,21117470,152354448]⟩,⟨[fr39,fr2,fr3,fr5,fr6,fr12,fr13,fr20,fr90,fr53,fr91,fr93,fr208,fr142],[2,11511177,23978547,21306575,8939157,10004747174,350,2373762,2814762,12833480,7988415,17399150,8939857,1408732]⟩,⟨[fr39,fr3,fr5,fr6,fr12,fr7,fr90,fr53,fr93,fr26,fr27,fr28,fr114,fr223],[2,10606738,19195706,11050026,10004747524,2373762,4223494,6461782,2126686,(-211146),2126686,700,2110869,10556574]⟩,⟨[fr39,fr1,fr40,fr3,fr5,fr12,fr7,fr93,fr125,fr26,fr27,fr28,fr127,fr107],[2,4223494,4094792,16904036,30245732,10004747524,2373762,13341196,21935568,(-43588830),13341196,700,8939157,26652514]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr7,fr93,fr125,fr26,fr27,fr28,fr117,fr118],[2,4094792,19883755,21306575,8939157,10004747524,2373762,1422320,7036973,(-22730797),1422320,700,(-1408732),(-4223494)]⟩,⟨[fr39,fr15,fr5,fr6,fr12,fr7,fr53,fr93,fr26,fr27,fr28,fr132,fr133,fr220],[6,12508035,63919725,26817471,30014242572,7121286,51048381,25377879,24854169,25377879,2100,42219136,4223494,63332757]⟩,⟨[fr39,fr40,fr3,fr5,fr6,fr12,fr7,fr90,fr93,fr125,fr26,fr27,fr28,fr142],[2,4094792,19883755,21306575,8939157,10004747524,2373762,2814762,1422320,7036973,(-22730797),1422320,700,1408732]⟩,⟨[fr234,fr1,fr15,fr4,fr44,fr6,fr34,fr13,fr235,fr7,fr42,fr53,fr51],[2,105145214,125490236,61913369,213374523,208928175,20181593922,10034579116,38797364,17289558,100,164287100,205854747]⟩,⟨[fr234,fr2,fr44,fr6,fr34,fr13,fr20,fr90,fr42,fr92,fr93,fr114,fr106,fr236],[6,295979572,863268874,798059656,60428389674,30103737348,51868674,315435642,263568768,25935087,25933587,197210218,953613886,402404295]⟩,⟨[fr234,fr33,fr15,fr2,fr44,fr6,fr34,fr13,fr20,fr90,fr42,fr93,fr114,fr223],[2,323634648,17290058,87133152,276229586,271783238,20142796558,10034579116,17289558,105145214,70566198,17289558,62855063,198144912]⟩,⟨[fr234,fr1,fr15,fr44,fr34,fr77,fr20,fr53,fr93,fr125,fr188,fr127,fr107,fr11],[6,315435642,1317327422,13339044,1061140962,840225984,51868674,1265457248,51868674,223579042,444494020,626784525,1881713128,30103737348]⟩,⟨[fr234,fr1,fr40,fr2,fr237,fr44,fr12,fr34,fr7,fr42,fr125,fr127,fr128,fr238],[2,105145214,815365978,2330555788,500,4446348,10034579116,73638326,17289558,100,832638772,208928175,500,940856714]⟩,⟨[fr234,fr1,fr33,fr15,fr44,fr12,fr34,fr7,fr93,fr127,fr107,fr126,fr18,fr158],[2,105145214,17272294,832639772,4446348,10034579116,73638326,17289558,416319636,208928175,832639172,416319636,999999800,308102194]⟩,⟨[fr234,fr1,fr15,fr44,fr12,fr34,fr7,fr53,fr93,fr125,fr127,fr107,fr26,fr27],[6,315435642,1317327422,13339044,30103737348,220914978,51868674,376469208,940856714,1557061102,626784525,1881713128,(-3604714216),940856714]⟩,⟨[fr234,fr1,fr15,fr44,fr12,fr34,fr20,fr91,fr93,fr188,fr127,fr107,fr157,fr18],[18,946306926,2686525018,40017132,90311212044,662744934,155606022,1341474252,4180028778,662744934,1880353575,5645139384,1265457248,10265455448]⟩,⟨[fr234,fr1,fr44,fr12,fr34,fr20,fr53,fr91,fr93,fr127,fr107,fr18,fr184,fr239],[4,210290428,8892696,20069158232,147276652,108217442,1209108980,958129508,2982605966,1076520061,2132693700,790890620,73638326,1317327422]⟩,⟨[fr234,fr1,fr44,fr12,fr34,fr139,fr42,fr91,fr93,fr208,fr18,fr240,fr25,fr241],[12,630871284,26678088,60207474696,441829956,884456654,61039266,1665279544,3300039755,811342223,5999998800,3229560183,988194002,2507138100]⟩,⟨[fr234,fr1,fr44,fr12,fr34,fr139,fr53,fr91,fr188,fr127,fr107,fr18,fr189,fr240],[40,2102904280,88926960,200691582320,1472766520,3876422679,3876412679,1292140893,3330557088,4178563500,8153662780,16123583321,4222213839,6586637110]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr234,fr1,fr33,fr15,fr44,fr12,fr34,fr42,fr18,fr189,fr195,fr241,fr249],[1,52572607,216027608,416319886,2223174,5017289558,36819163,50,499999900,8644779,153282740,208928175,207391461]⟩,⟨[fr234,fr1,fr44,fr12,fr34,fr20,fr53,fr93,fr188,fr107,fr18,fr241,fr250,fr251],[7,368008249,15562218,35121026906,257734141,60513453,290722163,60513453,640992273,2684995648,3209277137,1462497225,1813734591,1430476459]⟩,⟨[fr234,fr1,fr33,fr15,fr44,fr12,fr34,fr20,fr93,fr188,fr127,fr107,fr18,fr209],[10,525726070,2705306192,86450290,22231740,50172895580,368191630,86447790,86447790,815349714,1044640875,3434293936,4999999000,447158084]⟩,⟨[fr234,fr33,fr15,fr2,fr44,fr6,fr34,fr13,fr7,fr91,fr93,fr125,fr117,fr118],[6,481613222,1500,715667496,640123569,626784525,60428389674,30103737348,51868674,105144014,315432042,302132199,(-105147914),(-315435642)]⟩,⟨[fr234,fr33,fr15,fr2,fr44,fr6,fr34,fr13,fr7,fr91,fr93,fr125,fr132,fr133],[6,481613222,1500,715667496,640123569,626784525,60428389674,30103737348,51868674,105144014,315432042,302132199,(-2700),105145214]⟩,⟨[fr234,fr33,fr15,fr2,fr44,fr6,fr34,fr13,fr7,fr90,fr91,fr93,fr125,fr142],[6,481613222,1500,715667496,640123569,626784525,60428389674,30103737348,51868674,210287728,105144014,315432042,302132199,105147914]⟩,⟨[fr253,fr1,fr40,fr15,fr41,fr44,fr6,fr12,fr34,fr7,fr42,fr18,fr43],[2,99969900,583229170,500,536119300,118795168,101555922,10023556284,77999638,11778142,368166,593776112,159160025]⟩,⟨[fr253,fr1,fr2,fr44,fr6,fr12,fr34,fr235,fr7,fr42,fr254,fr102,fr255],[1,49984950,869570284,351012169,342392546,5011778142,330614404,291614585,5889071,184083,606784105,898398440,66227280]⟩,⟨[fr253,fr1,fr40,fr41,fr44,fr6,fr12,fr34,fr7,fr42,fr18,fr256,fr43],[2,99969900,583229170,536119300,118795168,101555922,10023556284,77999638,11778142,368166,593776112,500,159160025]⟩,⟨[fr253,fr1,fr40,fr44,fr34,fr13,fr7,fr42,fr18,fr256,fr17,fr79,fr60],[1,49984950,342392546,8619623,10062556103,5011778142,5889071,184083,499999900,420393783,420393533,50777961,104968993]⟩,⟨[fr253,fr1,fr40,fr2,fr3,fr44,fr6,fr34,fr13,fr7,fr42,fr254,fr61],[1,49984950,132454560,549172219,209420175,218557609,209937986,10062556103,5011778142,5889071,184083,209420425,159160025]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr7,fr42,fr18,fr259,fr79,fr60],[1,49984950,342392546,420393783,8619623,10062556103,5011778142,5889071,184083,499999900,420393533,50777961,104968993]⟩,⟨[fr253,fr1,fr40,fr2,fr44,fr6,fr34,fr13,fr7,fr42,fr61,fr68,fr102],[1,49984950,132454560,339752044,218557609,209937986,10062556103,5011778142,5889071,184083,159160025,209420425,209420175]⟩,⟨[fr253,fr1,fr40,fr44,fr34,fr13,fr7,fr42,fr18,fr259,fr61,fr260,fr256],[1,49984950,132454560,8619623,10062556103,5011778142,5889071,184083,499999900,210455547,159160025,209937986,420393783]⟩,⟨[fr253,fr1,fr40,fr44,fr34,fr13,fr7,fr42,fr51,fr18,fr259,fr261,fr262],[1,49984950,291614585,8619623,10062556103,5011778142,5889071,184083,420393783,499999900,210455547,210455797,261233758]⟩,⟨[fr253,fr1,fr40,fr2,fr3,fr44,fr6,fr34,fr13,fr7,fr42,fr68,fr84],[1,49984950,132454560,549172219,209420175,218557609,209937986,10062556103,5011778142,5889071,184083,209420425,159160025]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr7,fr42,fr51,fr18,fr70,fr83],[1,49984950,342392546,210455797,8619623,10062556103,5011778142,5889071,184083,209937986,499999900,210455547,50777961]⟩,⟨[fr253,fr1,fr40,fr44,fr6,fr34,fr13,fr7,fr42,fr51,fr75,fr18,fr84],[2,99969900,474329295,227695043,210455797,20125112206,10023556284,11778142,368166,209420175,500,158176612,108899875]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr12,fr34,fr7,fr42,fr26,fr66,fr67,fr68],[1,49984950,291614585,420393783,8619623,5011778142,38999819,5889071,184083,499999900,159160025,209937986,209420425]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr12,fr34,fr7,fr42,fr26,fr66,fr69,fr70],[1,49984950,291614585,420393783,8619623,5011778142,38999819,5889071,184083,499999900,159160025,209937986,210455547]⟩,⟨[fr253,fr1,fr40,fr3,fr44,fr6,fr12,fr34,fr7,fr42,fr75,fr26,fr61],[1,49984950,132454560,209420175,218557609,209937986,5011778142,38999819,5889071,184083,209420425,(-549172219),159160025]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr77,fr7,fr42,fr78,fr79,fr60],[1,49984950,342392546,420393783,8619623,10562556003,5011778142,499999900,5889071,184083,420393533,50777961,104968993]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr77,fr7,fr42,fr51,fr79,fr80],[2,99969900,684785092,500,17239246,21125112006,10023556284,999999800,11778142,368166,840787066,101555922,210455547]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr6,fr34,fr13,fr7,fr42,fr51,fr78,fr18],[1,49984950,291614585,108899875,59397584,50777961,10062556103,5011778142,5889071,184083,159160025,108899625,296888056]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr12,fr34,fr7,fr42,fr78,fr26,fr67,fr60],[2,99969900,583229170,840787566,17239246,10023556284,77999638,11778142,368166,536119300,999999800,101555922,159160025]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr77,fr7,fr42,fr82,fr83,fr60],[1,49984950,342392546,420393783,8619623,10562556003,5011778142,499999900,5889071,184083,420393533,50777961,104968993]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr77,fr7,fr42,fr51,fr83,fr80],[2,99969900,684785092,500,17239246,21125112006,10023556284,999999800,11778142,368166,840787066,101555922,210455547]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr6,fr34,fr13,fr7,fr42,fr51,fr82,fr18],[1,49984950,291614585,108899875,59397584,50777961,10062556103,5011778142,5889071,184083,159160025,108899625,296888056]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr12,fr34,fr7,fr42,fr84,fr85,fr26,fr67],[1,49984950,132454560,420393783,8619623,5011778142,38999819,5889071,184083,159160025,209420425,499999900,209937986]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr13,fr77,fr7,fr42,fr51,fr86,fr87],[1,49984950,342392546,210455797,8619623,10562556003,5011778142,499999900,5889071,184083,209937986,210455547,50777961]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr6,fr34,fr13,fr77,fr7,fr42,fr51,fr88],[2,99969900,474329545,500,227694793,210455547,20283289818,10023556284,158177612,11778142,368166,209420425,108899625]⟩,⟨[fr253,fr40,fr15,fr2,fr44,fr6,fr34,fr13,fr7,fr90,fr42,fr114,fr265],[6,1213568210,1500,363148864,892504804,840787066,60375336618,30070668852,35334426,299909700,301014198,209420425,536119300]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr253,fr1,fr40,fr15,fr44,fr34,fr77,fr20,fr93,fr125,fr188,fr127,fr107,fr11],[6,299909700,842678948,35335926,51717738,2355976846,2121977932,35334426,35334426,219505367,453504281,631366641,1883581478,30070668852]⟩,⟨[fr253,fr1,fr15,fr44,fr12,fr34,fr7,fr91,fr93,fr125,fr127,fr107,fr126,fr128],[42,2099367900,181958354,362024166,210494681964,1637992398,247340982,672067481,7940535878,3791659073,4419566487,13185070346,90973927,5833359508]⟩,⟨[fr253,fr1,fr40,fr15,fr44,fr12,fr34,fr20,fr91,fr93,fr188,fr127,fr107,fr18],[6,299909700,842678948,35335926,51717738,30070668852,233998914,35334426,439010734,1352366628,233998914,631366641,1883581478,2999999400]⟩,⟨[fr253,fr1,fr40,fr44,fr12,fr34,fr20,fr91,fr93,fr188,fr127,fr107,fr266,fr18],[6,299909700,789675059,51717738,30070668852,233998914,35334426,439010734,1352366628,233998914,631366641,1883581478,17667963,2982331437]⟩,⟨[fr253,fr40,fr2,fr237,fr44,fr6,fr34,fr13,fr7,fr91,fr93,fr125,fr117,fr118],[6,1649165210,832250664,1500,683084379,631366641,60375336618,30070668852,35334426,100522300,301565400,326695875,(-99972598),(-299909700)]⟩,⟨[fr253,fr40,fr15,fr44,fr6,fr34,fr20,fr91,fr93,fr132,fr133,fr134,fr18,fr11],[2,384892500,11778642,227694793,210455547,77999638,11778142,65880761,209420425,88303040,33323300,132455909,158177612,10023556284]⟩,⟨[fr253,fr40,fr2,fr3,fr237,fr44,fr6,fr34,fr13,fr7,fr93,fr132,fr133,fr136],[2,583229170,371238128,107223360,107223860,333242888,316003642,20125112206,10023556284,11778142,(-107223860),(-281462486),33323300,105548095]⟩,⟨[fr253,fr15,fr44,fr6,fr34,fr7,fr93,fr132,fr133,fr134,fr18,fr108,fr138,fr11],[2,242714142,216597054,199357808,77999638,11778142,242713642,418412518,33323300,583229170,202568568,242713642,11097739,10023556284]⟩,⟨[fr253,fr15,fr2,fr44,fr12,fr34,fr7,fr125,fr132,fr133,fr134,fr138,fr135],[2,500,2363148464,17239246,10023556284,77999638,11778142,840787066,(-67014766),33323300,583229170,210455547,1525572158]⟩,⟨[fr253,fr40,fr15,fr44,fr12,fr34,fr7,fr93,fr132,fr133,fr18,fr108,fr138,fr137],[2,583229170,840787566,17239246,10023556284,77999638,11778142,840787066,1614559366,33323300,999999800,840787066,210455547,1580018210]⟩,⟨[fr253,fr15,fr44,fr12,fr34,fr7,fr93,fr132,fr133,fr134,fr18,fr108,fr157,fr272],[3,1416148201,25858869,15035334426,116999457,17667213,629813958,1159105767,49984950,1107294033,1577483126,629813958,77483426,631366641]⟩,⟨[fr253,fr40,fr2,fr3,fr44,fr6,fr12,fr34,fr93,fr132,fr133,fr112,fr25,fr136],[2,583229170,371238128,107223360,333242888,316003642,10023556284,77999638,(-107223860),(-281462486),33323300,107223860,11778142,105548095]⟩,⟨[fr253,fr44,fr6,fr12,fr34,fr53,fr93,fr132,fr133,fr18,fr112,fr128,fr25,fr138],[18,927828402,772675188,90212006556,701996742,1655462770,1796795380,2990457866,299909700,801572028,1655467270,3452262650,106003278,1121424735]⟩,⟨[fr253,fr40,fr15,fr44,fr12,fr34,fr20,fr93,fr132,fr133,fr18,fr272,fr220,fr278],[1,126565489,420393783,8619623,5011778142,38999819,5889071,5889071,(-21729241),16661650,499999900,210455547,165049096,204048915]⟩,⟨[fr253,fr40,fr44,fr6,fr12,fr34,fr20,fr93,fr188,fr132,fr133,fr18,fr102,fr279],[2,418180074,227694793,210455547,10023556284,77999638,11778142,11778142,82524548,286639710,33323300,158177612,203201815,214980457]⟩,⟨[fr253,fr44,fr12,fr34,fr53,fr132,fr133,fr134,fr18,fr25,fr256,fr214,fr138],[2,17239246,10023556284,77999638,156001974,(-67014766),33323300,739231144,843997826,11778142,996789540,840787066,210455547]⟩,⟨[fr253,fr40,fr44,fr12,fr34,fr20,fr93,fr132,fr133,fr18,fr256,fr141,fr220,fr287],[1,126565489,8619623,5011778142,38999819,5889071,5889071,(-21729241),16661650,499999900,420393783,210455547,165049096,204048915]⟩,⟨[fr253,fr40,fr2,fr3,fr44,fr6,fr12,fr34,fr20,fr93,fr188,fr132,fr133,fr288],[2,418180074,45024203,203201815,227694793,210455547,10023556284,77999638,11778142,11778142,82524548,286639710,33323300,214980457]⟩,⟨[fr253,fr40,fr15,fr44,fr6,fr12,fr34,fr7,fr93,fr132,fr133,fr26,fr27,fr220],[2,55488695,209420925,227694793,210455547,10023556284,77999638,11778142,209420425,351826084,33323300,158177612,209420425,527740475]⟩,⟨[fr253,fr40,fr2,fr44,fr6,fr34,fr13,fr7,fr90,fr91,fr92,fr93,fr125,fr142],[6,1649165210,832256664,683085129,631365891,60375336618,30070668852,35334426,199937102,100521550,750,301563900,326697375,99972598]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE128rangex66:EvenRules53 128 ⟨17638632,2515766,-30528739,8939157,6325813,-2047446,-8699225,1186881,2111747,50,0,5000000000,14939,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.so yn ez ezr d0x0 d1x0
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 1 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.q.hr h.so h.pay.pole.1 ut yn ez d0x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 re ut yn d0x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 3 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 ut ay erz d0x0 d1x1 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 4 ζ h.q.hc h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 5 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn d0x0 d1x1 d3x0 d3x1 d3x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ay ez d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 7 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 8 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn ez kwz d0x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.hv.1 h.q.hs re ie d3x0 d4x0 d5x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.q.hi h.so re un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d2x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 h.q.hv.2 hw d0x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hc h.q.hv.2 h.bi h.so un ut uv yn hg ie hw d5x0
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
  ·rcases h.mains60 high.toHigh53 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.hv.2 h.bi h.so av yn cm hg ie lm la high.eq d0x0 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 r (102) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (50) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn hg ie la hw high.eq d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut yn high.eq d0x0 d3x0 d4x0 d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d5x1 d6x0
        ·rcases step53 k (76) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut hg high.eq d5x1 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ay high.eq d0x0 d2x0 d4x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay hg high.eq d2x0 d5x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 ut yn high.eq high.w2 d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn la high.eq d0x0 d1x1 d1x2 d3x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (127) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d3x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases step53 r (256) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d3x0 d3x1 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d3x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d3x1 d5x0 d6x0 d7x0
       ·rcases step53 k (255) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d3x0 d3x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hv.2 h.bi h.pay.pole.1 ut high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d4x0 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm la high.eq d0x0 d1x1 d3x1
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 r (85) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d3x0 d5x0
       ·rcases step53 a (2) with d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hi ay high.eq d0x0 d1x1 d1x2 d4x0 d5x0 d7x0
         ·rcases splitMultiple53 hb0 (by decide) (2) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d1x2 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut high.eq d0x0 d1x1 d2x0 d4x0 d5x0 d6x0 d7x0 d8x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay lm high.eq d0x0 d1x1 d2x0 d4x0 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.he.2 h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·rcases step53 a (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.he.2 h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.he.2 h.so h.pay.pole.1 ut yn lm high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.he.2 h.so h.pay.pole.1 ut yn cm lm la high.eq d0x0 d1x1 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 1 h.q.he.2 h.bi d0x0 d1x1 d2x0
   ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d1x1 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d3x0 d5x0 d6x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.he.1 ay hg high.eq d1x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d4x0 d6x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d1x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 w (173) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 hg high.eq d1x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x0 d3x0 d4x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d3x0 d6x0 d7x0
         ·rcases step53 w (174) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.1 hg high.eq d1x1 d5x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d3x0 d7x0 d8x0 d9x0
          ·rcases step53 k (86) with d9x0|d9x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d3x0 d8x0 d9x0 d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d1x1 d9x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d9x0 d11x0 d13x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay hg ie high.eq d1x1 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d3x0 d11x0 d12x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d1x1 d3x0 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d1x1 d4x0
      ·rcases step53 k (255) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d1x1 d3x0 d4x0 d5x0
       ·rcases step53 w (513) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d3x0 d3x1 d4x0 d6x0
        ·rcases step53 r (257) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (128) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 h.q.he.2 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d3x0 d3x1 d8x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d1x1 d3x1
   ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d1x1 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ay hg ie high.eq d1x1 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d3x0 d5x0 d6x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.he.1 ay hg high.eq d1x1 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie lm high.eq d0x0 d2x0 d3x0 d4x0 d6x0
      ·rcases step53 k (85) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d1x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 h.q.hv.2 ie high.w5 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 w (173) with d6x0|d6x0
        ·rcases splitMultiple53 hb0 (by decide) (2) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 hg high.eq d1x1 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ya ie high.eq high.w5 d0x0 d3x0 d4x0 d7x0
        ·rcases splitGap53 h.q.hp (by decide) (43) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d3x0 d6x0 d7x0
         ·rcases step53 w (174) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 5 h.q.he.1 hg high.eq d1x1 d5x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d3x0 d7x0 d8x0 d9x0
          ·rcases step53 k (86) with d9x0|d9x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d10x0 d11x0
             ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 1 h.q.hv.1 h.b0 h.so ay ie high.eq d3x0 d8x0 d9x0 d11x0 d12x0
              ·rcases splitMultiple53 hb0 (by decide) (2) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg ie high.eq d1x1 d9x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d9x0 d11x0 d13x0
           ·rcases step53 r (89) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 6 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d8x0 d10x0
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d10x0 d11x0
             ·rcases splitMultiple53 hb0 (by decide) (2) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 ut ay hg ie high.eq d1x1 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d3x0 d11x0 d12x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie lm high.eq d1x1 d3x0 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ay ie lm high.eq d1x1 d4x0
      ·rcases step53 k (255) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk8 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya ie high.eq d1x1 d3x0 d4x0 d5x0
       ·rcases step53 w (513) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d3x0 d3x1 d4x0 d6x0
        ·rcases step53 r (257) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x0 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (128) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 h.q.he.2 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d3x0 d3x1 d8x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay cm ie lm high.eq d1x1 d3x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 7 h.q.he.2 hg high.eq d0x1 d0x3 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm ie high.eq d0x0 d0x1 d0x5 d1x0 d2x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 6 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
theorem planE128spread1x66:EvenRules53 128 ⟨420393783,429013406,-499999900,210455547,159160025,-291614635,-209937986,5889071,49984950,50,0,5000000000,184083,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 17 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 18 ζ h.q.hc h.q.hi h.q.hv.1 h.b0 h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 19 ζ h.q.hc h.q.hv.1 h.b0 h.pay.pole.1 un ay ez erz kz d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 20 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
   ·rcases splitGap53 h.q.hp (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 3 h.q.he.2 d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 21 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 22 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk9 24 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn ez kwz d0x0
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
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.pay.pole.1 un yn hg d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.hv.1 h.b0 h.so h.pay.pole.1 un ue yn hg d2x0 d3x0 d4x0
     ·rcases step53 k (-1) with d4x0|d4x0
      ·rcases splitMultiple53 hb0 (by decide) (-1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.q.he.2 h.q.hK h.b0 h.so h.pay.pole.1 un yn hg d1x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 8 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie d4x0 d5x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·rcases splitMultiple53 hb0 (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.q.he.2 h.b0 un ut yn hg d1x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 4 h.q.hv.1 h.q.hv.2 hw d2x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so un ut yn hg d2x0 d5x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut yn hg d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 h.q.hv.2 hw d0x0 d4x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·rcases step53 w (3) with d5x0|d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hg d3x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hc h.q.he.2 h.b0 un ut yn hg d1x0 d2x0 d3x0 d5x0 d6x0
       ·rcases step53 r (3) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.q.he.2 h.b0 un ut yn hg hw d1x0 d2x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 h.q.he.2 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so un ut yn hg d4x0 d7x0
      ·rcases splitGap53 h.q.hp (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.he.2 h.b0 h.so un ut yn hg hw d0x0 d1x0 d5x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un yn hg d1x0 d1x2 d1x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un yn hg d1x0 d1x2 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 frk2 0 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.pay.pole.1 un yn hg d0x0 d1x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un yn hg d0x0 d3x0 d3x3 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 2 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un yn hg d3x0 d4x0 d5x0 d5x3
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 30 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so un ut uv yn hg hw d5x0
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
  ·rcases splitGap53 h.q.hp (by decide) (50) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut yn cm hg d0x0 d1x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 un uv ay high.eq high.w2 high.w5 d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 1 ζ h.q.hc h.q.hi h.b0 h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x1 d2x2
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 8 h.q.he.2 h.q.hi high.w2 d2x2 d3x0 d3x1
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 3 ζ h.q.hc h.q.he.2 h.b0 h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 ie high.w2 d2x1 d3x0 d3x1
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 3 ζ h.q.hc h.q.he.2 h.b0 h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 10 ie high.w2 d2x1 d3x0 d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 4 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d1x0 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 5 ζ h.q.he.2 h.q.hi h.b0 h.so un ay lm high.eq d1x0 d1x1 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 hb0 (by decide) (7) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 6 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so un ut yn high.eq d1x0 d1x1 d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 7 ζ h.q.hi h.b0 h.so un yn high.eq d1x0 d1x1 d2x0 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 r (256) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 8 ζ h.q.hi h.q.hv.1 h.b0 h.pay.pole.1 un yn high.w2 d1x0 d1x1 d2x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 9 ζ h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un yn high.eq d1x0 d1x1 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 k (256) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 5 h.q.hv.1 h.b0 h.so high.eq d1x0 d2x0 d4x0 d5x0 d6x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 10 ζ h.q.hi h.b0 h.pay.pole.1 un yn high.eq d1x0 d1x1 d2x0 d3x0 d4x0 d6x1 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 9 h.q.hv.1 ie lm high.eq d4x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 9 h.q.hv.1 ie lm high.eq d4x0 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (7) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 11 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 un high.eq d1x0 d1x1 d4x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 12 ζ h.b0 h.so h.pay.pole.1 un ie high.eq d1x0 d1x1 d3x0 d4x1 d4x2 d5x0 d6x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d4x1 d5x0
       ·rcases step53 i (0) with d6x0|d6x0
        ·rcases step53 k (256) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 6 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d1x0 d4x1 d4x2 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (128) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 5 h.q.he.2 lm d1x0 d4x1 d6x0 d8x0
          ·rcases step53 w (514) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 13 ζ h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ay high.eq d1x0 d1x1 d3x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 14 ζ h.q.he.2 h.b0 h.so h.pay.pole.1 un ay high.eq high.w5 d1x0 d1x1 d3x0 d6x0 d9x0
        ·rcases step53 w (513) with d7x0|d7x0
         ·rcases splitMultiple53 hb0 (by decide) (7) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 7 h.q.he.2 h.q.hv.1 h.b0 h.so high.eq d1x0 d4x2 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 15 ζ h.b0 h.pay.pole.1 un ie d1x0 d1x1 d2x0 d3x0 d5x0 d6x0 d7x0 d8x0
         ·rcases step53 k (255) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 6 h.q.hv.1 h.q.hv.2 h.b0 h.so d7x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.hv.2 ay ie lm high.eq d1x0 d7x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (128) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 10 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm d1x0 d9x0 d10x0
            ·rcases step53 w (515) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 16 ζ h.q.he.2 h.b0 h.pay.pole.1 un ay high.eq d1x0 d1x1 d3x0 d6x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 17 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so h.pay.pole.1 un ay high.eq high.w5 d1x0 d1x1 d11x0
     ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 11 h.q.he.2 h.q.hv.2 high.eq high.w2 d1x0 d3x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 18 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn high.eq d1x0 d1x1 d3x0 d3x1 d4x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 19 ζ h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn cm lm la high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE128Cert0x66

section ProofsBranchE256Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 209198476 (.sub (.v 0) (.v 1))) (.mul 134746785 (.v 1))) (.mul (-249929761) (.v 2))) (.mul 83484739 (.v 3))) (.mul 62609566 (.sub (.v 4) (.v 5)))) (.mul (-135876713) (.v 6))) (.mul (-83455838) (.sub (.v 7) (.v 5)))) (.mul 7869063 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 20817971 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr7:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr8:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr13:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr16:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr17:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr18:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr20:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr21:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr22:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr23:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr24:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr25:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def Bfr26:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def Bfr27:FQ.R:=.le (.sub (.add (.v 0) (.v 3)) (.v 2)) (.mul 2 (.k 0))
private noncomputable def Bfr28:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 2)
private noncomputable def Bfr29:FQ.R:=.le (.v 1) (.k 2)
private noncomputable def Bfr30:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 0) (.v 3)) (.v 2))
private noncomputable def Bfr31:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr32:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr33:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 4)
private noncomputable def Bfr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr35:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr36:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr37:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr39:FQ.R:=.le (.k 256) (.v 12)
private noncomputable def Bfr40:FQ.R:=.le (.v 12) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr41:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr42:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 12))
private noncomputable def Bfr43:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 209198476 (.sub (.v 0) (.v 1))) (.mul 134746785 (.v 1))) (.mul (-249929761) (.v 2))) (.mul 83484739 (.v 3))) (.mul 62609566 (.sub (.v 4) (.v 5)))) (.mul (-135876713) (.v 6))) (.mul (-83455838) (.sub (.v 7) (.v 5)))) (.mul 7869063 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 20817971 (.v 11))) (.mul 106042699 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 13))) (.k 0)
private noncomputable def Bfr44:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr45:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr46:FQ.R:=.le (.v 12) (.v 13)
private noncomputable def Bfr47:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) (-1))
private noncomputable def Bfr48:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr49:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr50:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr51:FQ.R:=.le (.mulr (.v 12) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr52:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr53:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 0)
private noncomputable def Bfr54:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr55:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 7)
private noncomputable def Bfr56:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr57:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr58:FQ.R:=.le (.mulr (.v 12) 1) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr59:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr60:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr61:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def Bfr62:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 2)
private noncomputable def Bfr63:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 51))
private noncomputable def Bfr64:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr65:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr66:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr67:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def Bfr68:FQ.R:=.le (.v 8) (.v 9)
private noncomputable def Bfr69:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr70:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 7)) (.v 4))
private noncomputable def Bfr71:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9))) (.v 5)) (.mul 2 (.k 51))
private noncomputable def Bfr72:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr73:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 38))
private noncomputable def Bfr74:FQ.R:=.le (.sub (.v 13) (.v 12)) (.v 11)
private noncomputable def Bfr75:FQ.R:=.le (.mul 4 (.add (.k 38) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr76:FQ.R:=.le (.v 12) (.mul 16 (.k 16))
private noncomputable def Bfr77:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr78:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mulr (.v 8) 2)
private noncomputable def Bfr79:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 8)
private noncomputable def Bfr80:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def Bfr81:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 39))
private noncomputable def Bfr82:FQ.R:=.le (.mul 4 (.add (.k 39) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr83:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 12)
private noncomputable def Bfr84:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 27))
private noncomputable def Bfr85:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr86:FQ.R:=.le (.v 12) (.mul 16 (.k 17))
private noncomputable def Bfr87:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 6) (.v 4)) (.v 7)) (.mul 2 (.v 5)))
private noncomputable def Bfr88:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 42))
private noncomputable def Bfr89:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 8)
private noncomputable def Bfr90:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mulr (.v 5) 2)
private noncomputable def Bfr91:FQ.R:=.le (.mul 4 (.add (.k 27) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr92:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr93:FQ.R:=.le (.v 5) (.mul 16 (.k 17))
private noncomputable def Bfr94:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 12)
private noncomputable def Bfr95:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr96:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr97:FQ.R:=.le (.mulr (.v 12) 3) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr98:FQ.R:=.eq (.v 13) (.v 12)
private noncomputable def Bfr99:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr100:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr101:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr102:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def Bfr103:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def Bfr104:FQ.R:=.le (.v 6) (.v 7)
private noncomputable def Bfr105:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr106:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr107:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr108:FQ.R:=.le (.v 4) (.k 342)
private noncomputable def Bfr109:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr110:FQ.R:=.eq (.v 7) (.v 6)
private noncomputable def Bfr111:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7))) (.v 3)) (.mul 2 (.k 2))
private noncomputable def Bfr112:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr113:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 4)
private noncomputable def Bfr114:FQ.R:=.le (.v 6) (.mul 16 (.k 16))
private noncomputable def Bfr115:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr116:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr117:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr118:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr119:FQ.R:=.le (.mulr (.v 7) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr120:FQ.R:=.eq (.v 8) (.v 7)
private noncomputable def Bfr121:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 6)) (.k 0)
private noncomputable def Bfr122:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 7)
private noncomputable def Bfr123:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 57))
private noncomputable def Bfr124:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 2))
private noncomputable def Bfr125:FQ.R:=.le (.mul 4 (.add (.k 57) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr126:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr127:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 48)))
private noncomputable def Bfr128:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 61))
private noncomputable def Bfr129:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 48)))
private noncomputable def Bfr130:FQ.R:=.le (.v 6) (.mul 16 (.k 18))
private noncomputable def Bfr131:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr132:FQ.R:=.le (.sub (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8))) (.v 4)) (.mul 2 (.k 2))
private noncomputable def Bfr133:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 7)
private noncomputable def Bfr134:FQ.R:=.le (.v 9) (.k 1988)
private noncomputable def Bfr135:FQ.R:=.le (.v 2) (.k 253)
private noncomputable def Bfr136:FQ.R:=.le (.add (.k 253) (.k 1)) (.v 3)
private noncomputable def Bfr137:FQ.R:=.le (.v 12) (.mul 16 (.k 19))
private noncomputable def Bfr138:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 53)))
private noncomputable def Bfr139:FQ.R:=.le (.v 6) (.mul 16 (.k 20))
private noncomputable def Bfr140:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 56)))
private noncomputable def Bfr141:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 71))
private noncomputable def Bfr142:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 56)))
private noncomputable def Bfr143:FQ.R:=.le (.v 6) (.mul 16 (.k 21))
private noncomputable def Bfr144:FQ.R:=.le (.mul 16 (.add (.k 21) (.k 1))) (.v 7)
private noncomputable def Bfr145:FQ.R:=.le (.v 2) (.k 293)
private noncomputable def Bfr146:FQ.R:=.le (.add (.k 293) (.k 1)) (.v 3)
private noncomputable def Bfr147:FQ.R:=.le (.v 12) (.mul 16 (.k 22))
private noncomputable def Bfr148:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 7)
private noncomputable def Bfr149:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 77))
private noncomputable def Bfr150:FQ.R:=.le (.mul 4 (.add (.k 77) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr151:FQ.R:=.le (.v 12) (.mul 16 (.k 23))
private noncomputable def Bfr152:FQ.R:=.le (.sub (.sub (.v 3) (.v 8)) (.v 4)) (.mul 2 (.neg (.k 64)))
private noncomputable def Bfr153:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 81))
private noncomputable def Bfr154:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 64)))
private noncomputable def Bfr155:FQ.R:=.le (.v 6) (.mul 16 (.k 24))
private noncomputable def Bfr156:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 7)
private noncomputable def Bfr157:FQ.R:=.le (.v 9) (.k 2628)
private noncomputable def Bfr158:FQ.R:=.le (.v 2) (.k 333)
private noncomputable def Bfr159:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def Bfr160:FQ.R:=.le (.v 12) (.mul 16 (.k 25))
private noncomputable def Bfr161:FQ.R:=.le (.mul 16 (.add (.k 25) (.k 1))) (.v 12)
private noncomputable def Bfr162:FQ.R:=.le (.v 2) (.v 3)
private noncomputable def Bfr163:FQ.R:=.le (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1)) (.mul 2 (.k 2))
private noncomputable def Bfr164:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 2)
private noncomputable def Bfr165:FQ.R:=.le (.mul 2 (.add (.neg (.k 64)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def Bfr166:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 2)
private noncomputable def Bfr167:FQ.R:=.le (.mul 2 (.add (.neg (.k 56)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def Bfr168:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 2)
private noncomputable def Bfr169:FQ.R:=.le (.mul 2 (.add (.neg (.k 53)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def Bfr170:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 2)
private noncomputable def Bfr171:FQ.R:=.le (.mul 2 (.add (.neg (.k 48)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def Bfr172:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def Bfr173:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr174:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 54))
private noncomputable def Bfr175:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr176:FQ.R:=.le (.mul 4 (.add (.k 54) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr177:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def Bfr178:FQ.R:=.le (.v 5) (.v 6)
private noncomputable def Bfr179:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 6)) (.v 3)) (.v 0))
private noncomputable def Bfr180:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr181:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr182:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr183:FQ.R:=.le (.mul 16 (.add (.k 16) (.k 1))) (.v 5)
private noncomputable def Bfr184:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.k 45))
private noncomputable def Bfr185:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr186:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr187:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr188:FQ.R:=.le (.v 4) (.k 364)
private noncomputable def Bfr189:FQ.R:=.le (.mul 4 (.add (.k 45) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def Bfr190:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr191:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 8)) (.v 5)) (.v 2))
private noncomputable def Bfr192:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr193:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr194:FQ.R:=.le (.add (.k 364) (.k 1)) (.v 4)
private noncomputable def Bfr195:FQ.R:=.le (.v 7) (.mul 16 (.k 17))
private noncomputable def Bfr196:FQ.R:=.le (.mul 16 (.add (.k 17) (.k 1))) (.v 7)
private noncomputable def Bfr197:FQ.R:=.le (.v 2) (.k 239)
private noncomputable def Bfr198:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr199:FQ.R:=.le (.add (.k 239) (.k 1)) (.v 3)
private noncomputable def Bfr200:FQ.R:=.le (.v 12) (.mul 16 (.k 18))
private noncomputable def Bfr201:FQ.R:=.le (.sub (.sub (.v 2) (.v 7)) (.v 3)) (.mul 2 (.neg (.k 51)))
private noncomputable def Bfr202:FQ.R:=.le (.v 6) (.mul 16 (.k 19))
private noncomputable def Bfr203:FQ.R:=.le (.v 4) (.v 5)
private noncomputable def Bfr204:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def Bfr205:FQ.R:=.le (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1)) (.mul 2 (.k 1))
private noncomputable def Bfr206:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 4)
private noncomputable def Bfr207:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.k 53))
private noncomputable def Bfr208:FQ.R:=.le (.mul 4 (.add (.k 53) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def Bfr209:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 68))
private noncomputable def Bfr210:FQ.R:=.le (.mul 4 (.add (.k 53) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def Bfr211:FQ.R:=.le (.sub (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8))) (.v 4)) (.mul 2 (.k 1))
private noncomputable def Bfr212:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 7)
private noncomputable def Bfr213:FQ.R:=.le (.v 9) (.k 2187)
private noncomputable def Bfr214:FQ.R:=.le (.v 2) (.k 279)
private noncomputable def Bfr215:FQ.R:=.le (.add (.k 279) (.k 1)) (.v 3)
private noncomputable def Bfr216:FQ.R:=.le (.v 12) (.mul 16 (.k 21))
private noncomputable def Bfr217:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 74))
private noncomputable def Bfr218:FQ.R:=.le (.mul 4 (.add (.k 74) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr219:FQ.R:=.le (.mul 16 (.add (.k 22) (.k 1))) (.v 4)
private noncomputable def Bfr220:FQ.R:=.le (.add (.sub (.sub (.v 2) (.v 0)) (.v 3)) (.mul 2 (.v 1))) (.mul 4 (.k 61))
private noncomputable def Bfr221:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def Bfr222:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 78))
private noncomputable def Bfr223:FQ.R:=.le (.mul 4 (.add (.k 61) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def Bfr224:FQ.R:=.le (.v 6) (.mul 16 (.k 23))
private noncomputable def Bfr225:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 7)
private noncomputable def Bfr226:FQ.R:=.le (.v 9) (.k 2507)
private noncomputable def Bfr227:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr228:FQ.R:=.le (.mul 16 (.add (.k 23) (.k 1))) (.v 6)
private noncomputable def Bfr229:FQ.R:=.le (.v 4) (.k 513)
private noncomputable def Bfr230:FQ.R:=.le (.sub (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7))) (.v 3)) (.mul 2 (.k 1))
private noncomputable def Bfr231:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 4)
private noncomputable def Bfr232:FQ.R:=.le (.mul 16 (.add (.k 24) (.k 1))) (.v 12)
private noncomputable def Bfr233:FQ.R:=.le (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 3))) (.v 1)) (.mul 2 (.k 1))
private noncomputable def Bfr234:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 2)
private noncomputable def Bfr235:FQ.R:=.le (.mul 2 (.add (.neg (.k 51)) (.k 1))) (.sub (.sub (.v 0) (.v 3)) (.v 1))
private noncomputable def Bfr236:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def Bfr237:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.sub (.mul 3 (.v 0)) (.mul 2 (.v 5))) (.v 1))
private noncomputable def Bfr238:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 41))
private noncomputable def Bfr239:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def Bfr240:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr241:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr242:FQ.R:=.le (.mul 4 (.add (.k 41) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def Bfr243:FQ.R:=.le (.v 7) (.mul 16 (.k 16))
private noncomputable def Bfr244:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 42))
private noncomputable def Bfr245:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr246:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 4) (.v 2)) (.v 5)) (.mul 2 (.v 3)))
private noncomputable def Bfr247:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr248:FQ.R:=.le (.sub (.sub (.v 4) (.v 13)) (.v 6)) (.mul 2 (.neg (.k 45)))
private noncomputable def Bfr249:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 58))
private noncomputable def Bfr250:FQ.R:=.le (.mul 4 (.add (.k 58) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr251:FQ.R:=.le (.mul 2 (.add (.neg (.k 45)) (.k 1))) (.sub (.sub (.v 4) (.v 13)) (.v 6))
private noncomputable def Bfr252:FQ.R:=.eq (.v 13) (.mul 2 (.v 12))
private noncomputable def Bfr253:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def Bfr254:FQ.R:=.eq (.v 13) (.mul 3 (.v 12))
private noncomputable def Bfr255:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr256:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr257:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 7)
private noncomputable def Bfr258:FQ.R:=.le (.mulr (.v 12) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr259:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr260:FQ.R:=.le (.mul 4 (.v 12)) (.v 11)
private noncomputable def Bfr261:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr262:FQ.R:=.le (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 25))
private noncomputable def Bfr263:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def Bfr264:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr265:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr266:FQ.R:=.le (.mul 4 (.add (.k 25) (.k 1))) (.add (.sub (.sub (.v 3) (.v 1)) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr267:FQ.R:=.le (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2))) (.mul 4 (.k 40))
private noncomputable def Bfr268:FQ.R:=.le (.mul 4 (.add (.k 40) (.k 1))) (.add (.add (.v 0) (.v 4)) (.mul 2 (.v 2)))
private noncomputable def Bfr269:FQ.R:=.le (.v 5) (.mul 16 (.k 16))
private noncomputable def Bfr270:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 405834477 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 209798571 (.v 3))) (.mul 158458578 (.sub (.v 4) (.v 5)))) (.mul (-293101492) (.v 6))) (.mul (-209813294) (.sub (.v 7) (.v 5)))) (.mul 6888769 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 51471560 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr271:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr272:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr273:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 500000450 (.sub (.v 0) (.v 1))) (.mul 405834477 (.v 1))) (.mul (-499999900) (.v 2))) (.mul 209798571 (.v 3))) (.mul 158458578 (.sub (.v 4) (.v 5)))) (.mul (-293101492) (.v 6))) (.mul (-209813294) (.sub (.v 7) (.v 5)))) (.mul 6888769 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 51471560 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 107687 (.v 13))) (.k 0)
private noncomputable def Bfr274:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr275:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr276:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def Bfr277:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr278:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr279:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 2)
private noncomputable def Bfr280:FQ.R:=.le (.sub (.add (.v 0) (.v 2)) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr281:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.add (.v 3) (.v 7)) (.v 6))
private noncomputable def Bfr282:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def Bfr283:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr284:FQ.R:=.le (.v 5) (.v 4)
private noncomputable def Bfr285:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr286:FQ.R:=.le (.mulr (.v 7) 0) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def Bfr287:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr288:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 38))
private noncomputable def Bfr289:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr290:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def Bfr291:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr292:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 7) (.v 4)) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr293:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 55))
private noncomputable def Bfr294:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr295:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr296:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def Bfr297:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr298:FQ.R:=.le (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6))) (.mul 4 (.k 54))
private noncomputable def Bfr299:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def Bfr300:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr301:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr302:FQ.R:=.le (.mulr (.v 8) 3) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr303:FQ.R:=.eq (.v 9) (.v 8)
private noncomputable def Bfr304:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def Bfr305:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.add (.sub (.sub (.v 5) (.v 3)) (.v 6)) (.mul 2 (.v 4)))
private noncomputable def Bfr306:FQ.R:=.le (.add (.add (.v 2) (.v 6)) (.mul 2 (.v 4))) (.mul 4 (.k 55))
private noncomputable def Bfr307:FQ.R:=.le (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr308:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 9)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 5))
private noncomputable def Bfr309:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def Bfr310:FQ.R:=.eq (.v 9) (.mul 3 (.v 8))
private noncomputable def Bfr311:FQ.R:=.le (.mulr (.v 8) 8) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def Bfr312:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr313:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 128))
private noncomputable def Bfr314:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def Bfr315:FQ.R:=.le (.mul 4 (.add (.k 128) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr316:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 136))
private noncomputable def Bfr317:FQ.R:=.le (.mul 4 (.add (.k 136) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr318:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 144))
private noncomputable def Bfr319:FQ.R:=.le (.mul 4 (.add (.k 144) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr320:FQ.R:=.le (.mul 16 (.add (.k 18) (.k 1))) (.v 8)
private noncomputable def Bfr321:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 152))
private noncomputable def Bfr322:FQ.R:=.le (.mul 4 (.add (.k 152) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr323:FQ.R:=.le (.mul 16 (.add (.k 19) (.k 1))) (.v 8)
private noncomputable def Bfr324:FQ.R:=.le (.add (.add (.v 3) (.v 7)) (.mul 2 (.v 5))) (.mul 4 (.k 160))
private noncomputable def Bfr325:FQ.R:=.le (.mul 4 (.add (.k 160) (.k 1))) (.add (.add (.v 3) (.v 8)) (.mul 2 (.v 6)))
private noncomputable def Bfr326:FQ.R:=.le (.v 12) (.mul 16 (.k 20))
private noncomputable def Bfr327:FQ.R:=.le (.mul 16 (.add (.k 20) (.k 1))) (.v 12)
private noncomputable def Bfr328:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr329:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def Bfr330:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr331:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr332:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4)))) (.add (.mul 3 (.sub (.v 3) (.v 0))) (.v 2))
private noncomputable def Bfr333:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr334:FQ.R:=.le (.sub (.sub (.mul 3 (.v 1)) (.mul 2 (.v 4))) (.v 2)) (.mul 2 (.k 1))
private noncomputable def Bfr335:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr336:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mulr (.v 12) 8)
private noncomputable def Bfr337:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13))) (.v 6))
private noncomputable def Bfr338:FQ.R:=.le (.mulr (.v 12) 9) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr64,Bfr289],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr330,Bfr289,Bfr331],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr277,Bfr278,Bfr279,Bfr280],[2,1,3,2]⟩,⟨[Bfr23,Bfr272,Bfr328,Bfr72],[3,1,1,2]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr24,Bfr28,Bfr29,Bfr30],[1,1,1,1]⟩,⟨[Bfr14,Bfr162,Bfr163,Bfr164,Bfr165],[2,1,1,1,3]⟩,⟨[Bfr14,Bfr162,Bfr163,Bfr166,Bfr167],[2,1,1,1,3]⟩,⟨[Bfr14,Bfr162,Bfr163,Bfr168,Bfr169],[2,1,1,1,3]⟩,⟨[Bfr14,Bfr162,Bfr163,Bfr170,Bfr171],[2,1,1,1,3]⟩,⟨[Bfr162,Bfr182,Bfr233,Bfr234,Bfr235],[1,2,1,1,3]⟩,⟨[Bfr245,Bfr3,Bfr54,Bfr297,Bfr182],[3,2,1,1,2]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr23,Bfr24,Bfr25,Bfr26,Bfr27],[1,1,2,1,1]⟩,⟨[Bfr2,Bfr14,Bfr282,Bfr173,Bfr64,Bfr112],[4,1,1,1,3,2]⟩,⟨[Bfr23,Bfr332,Bfr333,Bfr334,Bfr64],[1,1,3,2,3]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr23,Bfr90,Bfr91,Bfr92,Bfr93],[8,1,2,2,2]⟩,⟨[Bfr203,Bfr204,Bfr182,Bfr205,Bfr206,Bfr207],[2,(-3),4,2,2,3]⟩,⟨[Bfr203,Bfr204,Bfr182,Bfr205,Bfr219,Bfr220],[2,(-3),4,2,2,3]⟩,⟨[Bfr177,Bfr204,Bfr180,Bfr181,Bfr182,Bfr236],[2,1,1,2,2,1]⟩,⟨[Bfr14,Bfr177,Bfr204,Bfr180,Bfr181,Bfr237],[2,2,1,1,2,1]⟩,⟨[Bfr23,Bfr90,Bfr266,Bfr268,Bfr269],[8,1,2,2,2]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr177,Bfr178,Bfr179,Bfr180,Bfr181,Bfr182,Bfr183,Bfr184],[4,2,(-1),2,4,8,2,3]⟩,⟨[Bfr14,Bfr185,Bfr105,Bfr186,Bfr187,Bfr107,Bfr188,Bfr189],[9,5,4,3,6,5,1,2]⟩,⟨[Bfr23,Bfr178,Bfr263,Bfr264,Bfr265,Bfr90,Bfr266,Bfr267],[2,2,(-1),(-6),2,1,3,2]⟩,⟨[Bfr14,Bfr105,Bfr186,Bfr187,Bfr77,Bfr107],[3,3,1,2,1,2]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr102,Bfr14,Bfr103,Bfr104,Bfr105,Bfr106,Bfr107,Bfr108],[1,3,4,4,3,1,3,3]⟩,⟨[Bfr14,Bfr105,Bfr106,Bfr109,Bfr110,Bfr111,Bfr112,Bfr113,Bfr114],[3,3,1,3,4,1,3,3,4]⟩,⟨[Bfr14,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr112,Bfr129,Bfr130],[6,6,2,3,1,3,4,3,1]⟩,⟨[Bfr14,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr112,Bfr138,Bfr139],[6,6,2,3,1,3,4,3,1]⟩,⟨[Bfr14,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr112,Bfr142,Bfr143],[6,6,2,3,1,3,4,3,1]⟩,⟨[Bfr14,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr112,Bfr154,Bfr155],[6,6,2,3,1,3,4,3,1]⟩,⟨[Bfr14,Bfr185,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr201,Bfr202],[6,4,2,2,3,1,3,3,1]⟩,⟨[Bfr14,Bfr185,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr210,Bfr139],[12,8,4,4,9,2,6,3,2]⟩,⟨[Bfr14,Bfr185,Bfr105,Bfr106,Bfr109,Bfr110,Bfr107,Bfr223,Bfr224],[12,8,4,4,9,2,6,3,2]⟩,⟨[Bfr14,Bfr104,Bfr105,Bfr106,Bfr107,Bfr227,Bfr228,Bfr229],[3,4,3,1,3,1,4,3]⟩,⟨[Bfr14,Bfr185,Bfr106,Bfr109,Bfr110,Bfr230,Bfr231,Bfr155],[3,3,1,3,4,1,3,4]⟩,⟨[Bfr2,Bfr37,Bfr14,Bfr66,Bfr284,Bfr69,Bfr285,Bfr286],[14,4,2,2,2,2,6,1]⟩,⟨[Bfr245,Bfr106,Bfr294,Bfr272,Bfr110,Bfr295,Bfr296,Bfr246,Bfr114],[193,2,12,33,40,33,66,60,40]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr115,Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr122,Bfr123],[8,24,24,8,18,3,4,12,5,6]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr126,Bfr127,Bfr128],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr126,Bfr133,Bfr135],[6,6,2,6,3,4,4,5,6]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr126,Bfr140,Bfr141],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr126,Bfr144,Bfr145],[6,6,2,6,3,4,4,5,6]⟩,⟨[Bfr115,Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr148,Bfr149],[8,24,24,8,18,3,4,12,5,6]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr126,Bfr152,Bfr153],[18,18,6,11,1,3,9,4,5,2]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr126,Bfr156,Bfr158],[6,6,2,6,3,4,4,5,6]⟩,⟨[Bfr14,Bfr172,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr173,Bfr174],[24,5,24,8,18,3,4,12,8,6]⟩,⟨[Bfr14,Bfr185,Bfr190,Bfr105,Bfr191,Bfr192,Bfr120,Bfr193,Bfr194,Bfr195],[5,3,4,2,4,1,12,4,9,12]⟩,⟨[Bfr14,Bfr185,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr196,Bfr197],[6,4,2,2,6,3,4,5,6]⟩,⟨[Bfr14,Bfr185,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr208,Bfr209],[36,8,28,12,27,2,6,18,5,4]⟩,⟨[Bfr14,Bfr185,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr212,Bfr214],[6,4,2,2,6,3,4,5,6]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr173,Bfr144,Bfr217],[24,24,8,18,3,4,12,8,5,6]⟩,⟨[Bfr14,Bfr185,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr121,Bfr221,Bfr222],[36,8,28,12,27,2,6,18,5,4]⟩,⟨[Bfr14,Bfr239,Bfr105,Bfr240,Bfr192,Bfr120,Bfr241,Bfr242,Bfr243,Bfr112],[33,33,33,1,6,20,33,30,20,80]⟩,⟨[Bfr245,Bfr14,Bfr185,Bfr239,Bfr240,Bfr192,Bfr120,Bfr241,Bfr243,Bfr246],[47,33,33,33,1,6,20,33,20,30]⟩,⟨[Bfr245,Bfr14,Bfr185,Bfr239,Bfr240,Bfr192,Bfr120,Bfr241,Bfr246,Bfr243],[47,33,33,33,1,6,20,33,30,20]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr2,Bfr65,Bfr14,Bfr66,Bfr67,Bfr68,Bfr69,Bfr70,Bfr71,Bfr72,Bfr73],[23,9,3,3,4,4,11,(-3),1,2,6]⟩,⟨[Bfr77,Bfr2,Bfr37,Bfr65,Bfr14,Bfr66,Bfr68,Bfr70,Bfr78,Bfr71,Bfr79],[5,21,9,9,3,3,8,(-9),3,5,2]⟩,⟨[Bfr2,Bfr65,Bfr14,Bfr66,Bfr68,Bfr69,Bfr70,Bfr87,Bfr88,Bfr89],[14,6,2,2,2,6,(-1),1,4,2]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr131,Bfr132,Bfr126,Bfr133,Bfr134],[228,228,55,180,60,160,3,10,63,20,3]⟩,⟨[Bfr14,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr131,Bfr132,Bfr126,Bfr156,Bfr157],[228,228,55,180,60,160,3,10,63,20,3]⟩,⟨[Bfr14,Bfr185,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr131,Bfr211,Bfr212,Bfr213],[228,63,165,55,180,60,160,3,10,20,3]⟩,⟨[Bfr14,Bfr185,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr131,Bfr211,Bfr225,Bfr226],[228,63,165,55,180,60,160,3,10,20,3]⟩,⟨[Bfr14,Bfr185,Bfr299,Bfr116,Bfr300,Bfr301,Bfr302,Bfr303,Bfr304,Bfr305,Bfr306],[99,80,99,19,3,18,20,60,99,50,40]⟩,⟨[Bfr31,Bfr2,Bfr65,Bfr14,Bfr67,Bfr308,Bfr309,Bfr310,Bfr311,Bfr312,Bfr313],[5,29,45,36,108,3,18,(-12),9,43,54]⟩,⟨[Bfr31,Bfr2,Bfr65,Bfr14,Bfr308,Bfr309,Bfr310,Bfr311,Bfr312,Bfr79,Bfr316],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr31,Bfr2,Bfr65,Bfr14,Bfr308,Bfr309,Bfr310,Bfr311,Bfr312,Bfr89,Bfr318],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr31,Bfr2,Bfr65,Bfr14,Bfr308,Bfr309,Bfr310,Bfr311,Bfr312,Bfr320,Bfr321],[5,29,45,36,3,18,(-12),9,43,108,54]⟩,⟨[Bfr31,Bfr2,Bfr65,Bfr14,Bfr308,Bfr309,Bfr310,Bfr311,Bfr312,Bfr323,Bfr324],[5,29,45,36,3,18,(-12),9,43,108,54]⟩]
private theorem Bfrk9:FQ.allOk 10 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12],[1,20817971,60315513,60314563,14137128,5108146,4514491,3354572,18056664,117820049,3354572,(-55210483),5015738126]⟩,⟨[Bfr0,Bfr1,Bfr13,Bfr14,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr16,Bfr11,Bfr17],[10,208179710,42258849,150012972,422578990,471950892,50157381260,662575502,78690630,305747021,278089790,1053020109]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr15,Bfr5,Bfr7,Bfr8,Bfr9,Bfr11,Bfr18,Bfr19],[1,20817971,77213558,69343545,5108146,5015738126,5108146,7869063,19216583,143747076,(-81137510),7869063,27086946]⟩,⟨[Bfr0,Bfr1,Bfr14,Bfr3,Bfr4,Bfr15,Bfr5,Bfr20,Bfr6,Bfr11,Bfr21,Bfr22,Bfr17],[7,145725797,109486819,213778318,416870338,35110166882,281837947,82026975,55083441,545159446,295811943,106892484,951136991]⟩,⟨[Bfr0,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr7,Bfr8,Bfr10,Bfr11,Bfr19,Bfr32,Bfr33],[2,41635942,435471938,148903382,10031476252,10216292,166940577,499859522,166940577,(-166969478),228106096,151202451,292188610]⟩,⟨[Bfr0,Bfr1,Bfr34,Bfr2,Bfr3,Bfr4,Bfr15,Bfr5,Bfr8,Bfr9,Bfr11,Bfr35],[1,20817971,20127432,53606369,53605419,20846272,5015738126,5108146,11347520,104401761,(-41792195),7869063]⟩,⟨[Bfr270,Bfr1,Bfr2,Bfr14,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr9,Bfr10,Bfr11,Bfr12],[4,205886240,946057592,95201762,321554340,150311314,150308712,1301,27553775,1172405968,27553775,(-538571656),20055110152]⟩,⟨[Bfr270,Bfr1,Bfr13,Bfr14,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr9,Bfr271,Bfr17],[5,257357800,118257199,69629441,401942925,138516381,25068887690,187885890,34443845,674035691,298931297,791471769]⟩,⟨[Bfr270,Bfr1,Bfr31,Bfr2,Bfr3,Bfr4,Bfr15,Bfr5,Bfr7,Bfr9,Bfr11,Bfr18,Bfr19],[1,51471560,30688559,250291936,56588795,37577178,5013777538,37577178,6888769,299991562,(-141532984),6888769,6890070]⟩,⟨[Bfr270,Bfr1,Bfr31,Bfr2,Bfr15,Bfr5,Bfr7,Bfr9,Bfr10,Bfr11,Bfr21,Bfr32,Bfr272],[1,51471560,5232928,86203084,5013777538,37577178,25677358,293101492,100833015,(-134642914),75155657,18788589,94165973]⟩,⟨[Bfr270,Bfr1,Bfr2,Bfr3,Bfr4,Bfr15,Bfr5,Bfr7,Bfr8,Bfr11,Bfr21,Bfr22,Bfr182],[3,154414680,1030197160,1141136538,412723096,15041332614,112731534,20666307,879304476,775367296,579316817,299991562,1271361715]⟩,⟨[Bfr270,Bfr1,Bfr34,Bfr2,Bfr14,Bfr3,Bfr4,Bfr15,Bfr5,Bfr247,Bfr11,Bfr21,Bfr35],[5,257357800,1465507460,651476556,453434357,136395208,787869014,25068887690,187885890,265547717,792292890,265547717,299991562]⟩]
private theorem Bfrk10:FQ.allOk 12 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr36,Bfr2,Bfr37,Bfr3,Bfr4,Bfr5,Bfr38,Bfr7,Bfr39,Bfr9,Bfr10,Bfr40],[2,41635942,2600,138688990,54171292,138687090,10216292,20073168796,10031476252,15738126,73268447,271756026,15738126,73268447]⟩,⟨[Bfr0,Bfr1,Bfr34,Bfr31,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr8,Bfr41,Bfr42],[1,20817971,108534388,15994805,18804832,55646859,10036584398,5015738126,7869063,31304783,27342325,34800587,31304783]⟩,⟨[Bfr270,Bfr1,Bfr36,Bfr31,Bfr2,Bfr3,Bfr4,Bfr5,Bfr38,Bfr7,Bfr39,Bfr9,Bfr10,Bfr40],[2,102943120,2602,47599580,473028796,113177590,75154356,20130264508,10027555076,13777538,134644215,586205586,13777538,134644215]⟩,⟨[Bfr270,Bfr1,Bfr34,Bfr2,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr271,Bfr41,Bfr42],[1,51471560,293101492,75737228,37577328,131743301,10065132254,5013777538,6888769,79229289,24381962,80388585,79229289]⟩]
private theorem Bfrk11:FQ.allOk 13 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr43,Bfr1,Bfr34,Bfr37,Bfr44,Bfr3,Bfr4,Bfr5,Bfr38,Bfr45,Bfr6,Bfr39,Bfr46,Bfr47],[1,20817971,29834014,11347520,104401761,53605419,20846272,10191781551,5015738126,155197153,7869063,31304833,50,31304783]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr3,Bfr5,Bfr38,Bfr45,Bfr48,Bfr6,Bfr39,Bfr46,Bfr49,Bfr50,Bfr51],[2,41635942,209825542,148903382,20632696346,10031476252,267338940,292188610,15738126,100,100,232520582,333881154,83484739]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr13,Bfr3,Bfr4,Bfr52,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr53,Bfr54],[2,41635942,27039842,9933146,57475956,91427426,59668028,20073168796,10031476252,15738126,100,100,27808979,134149818]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr37,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr39,Bfr46,Bfr53,Bfr55,Bfr56],[2,41635942,59668028,22695040,2809077,146094305,10031476252,10216292,15738126,100,100,62609566,104401761,(-107212738)]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr37,Bfr3,Bfr4,Bfr5,Bfr38,Bfr45,Bfr6,Bfr39,Bfr46,Bfr57,Bfr58],[2,41635942,59668028,22695040,107210838,41692544,20383563102,10031476252,310394306,15738126,41792295,100,208803522,41792195]⟩,⟨[Bfr43,Bfr1,Bfr2,Bfr59,Bfr14,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr60,Bfr61,Bfr62,Bfr63,Bfr64],[2,41635942,394271838,113184526,298162298,20073168796,10031476252,15738126,65609006,345705208,223532840,(-336717366),140048101,163864812,475734408]⟩,⟨[Bfr43,Bfr34,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr74,Bfr46,Bfr61,Bfr54,Bfr62,Bfr72,Bfr75,Bfr76],[4,258538404,75219328,222587436,40146337592,20062952504,31476252,83271884,222474432,(-69601174),109369300,90418545,93812268,69601174,41634542]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr59,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr46,Bfr60,Bfr54,Bfr62,Bfr80,Bfr81],[5,104089855,89614109,37869963,76591671,288453032,50182921990,25078690630,39345315,125219282,3606876,81409173,62609641,62609516,41476839]⟩,⟨[Bfr43,Bfr34,Bfr31,Bfr3,Bfr4,Bfr5,Bfr38,Bfr7,Bfr74,Bfr46,Bfr61,Bfr54,Bfr62,Bfr82,Bfr76],[2,155499412,57398218,42855706,106047676,20073168796,10031476252,15738126,41635942,105991174,(-32177566),75668818,46520783,47915692,28686334]⟩,⟨[Bfr43,Bfr1,Bfr36,Bfr31,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr46,Bfr61,Bfr54,Bfr62,Bfr83,Bfr84],[2,41635942,9933146,46906134,37609664,111293718,20073168796,10031476252,15738126,69601274,(-34800587),54684650,27808979,13983316,34800587]⟩,⟨[Bfr43,Bfr34,Bfr2,Bfr37,Bfr59,Bfr4,Bfr5,Bfr38,Bfr6,Bfr74,Bfr46,Bfr61,Bfr62,Bfr85,Bfr86],[2,178115174,124067200,28313194,112828992,148903382,20073168796,10031476252,15738126,41635942,148846880,(-53605419),65418643,59223573,23626348]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr31,Bfr2,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr46,Bfr60,Bfr61,Bfr62,Bfr94],[10,208179710,89536618,4971946,4981446,90356376,417266242,100365843980,50157381260,78690630,417607544,208803522,(-208803522),208646069,315406]⟩,⟨[Bfr43,Bfr1,Bfr36,Bfr3,Bfr5,Bfr7,Bfr39,Bfr49,Bfr95,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr12],[6,124907826,3406862,446710146,30648876,47214378,215555,145948374,267061568,848399082,30648876,1353630192,250454217,751147096,30094428756]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr6,Bfr39,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr99,Bfr100],[18,374723478,63806236,1340130438,90283286268,91946628,141643134,646665,751488198,2629697490,4445150048,751362651,2253441288,321647246,53585650]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr95,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr101],[6,124907826,69567325,446710146,30094428756,30648876,47214378,215555,267061568,848399082,30648876,1572552753,250454217,751147096,72974187]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr15,Bfr5,Bfr7,Bfr49,Bfr95,Bfr61,Bfr54,Bfr98,Bfr124,Bfr17,Bfr125,Bfr86],[1,20817971,74451691,5015738126,5108146,7869063,24324729,53023838,83455838,225605032,69534690,57359208,225463591,83484739,69534690]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr124,Bfr17,Bfr136,Bfr137],[3,62453913,177480030,223355073,15047214378,15324438,23607189,75586775,250367514,749789283,208604070,5108146,19023413,250454217,208604070]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr124,Bfr17,Bfr146,Bfr147],[3,62453913,177480030,223355073,15047214378,15324438,23607189,75586775,250367514,749789283,208604070,5108146,19023413,250454217,208604070]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr15,Bfr5,Bfr7,Bfr49,Bfr95,Bfr61,Bfr54,Bfr98,Bfr124,Bfr17,Bfr150,Bfr151],[1,20817971,74451691,5015738126,5108146,7869063,24324729,53023838,83455838,225605032,69534690,57359208,225463591,83484739,69534690]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr124,Bfr17,Bfr159,Bfr160],[3,62453913,177480030,223355073,15047214378,15324438,23607189,75586775,250367514,749789283,208604070,5108146,19023413,250454217,208604070]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr15,Bfr5,Bfr7,Bfr49,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr124,Bfr17,Bfr161],[6,124907826,446710146,30094428756,30648876,47214378,145948374,318143028,1001643462,1353630192,250454217,751147096,10216292,17025722,215555]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr175,Bfr32,Bfr176,Bfr76],[2,41635942,159776267,148903382,10031476252,10216292,187815750,48688468,166911676,438145439,139069380,61714083,172077624,166969478,139069380]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr175,Bfr19,Bfr198,Bfr199,Bfr200],[3,62453913,223355073,15047214378,15324438,23607189,75586775,250367514,661049268,208604070,88740015,247196632,5108146,250454217,208604070]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr175,Bfr19,Bfr198,Bfr215,Bfr216],[3,62453913,223355073,15047214378,15324438,23607189,75586775,250367514,661049268,208604070,88740015,247196632,5108146,250454217,208604070]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr37,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr98,Bfr198,Bfr218,Bfr147],[1,20817971,201138862,24324729,74451691,5015738126,5108146,7869063,53023838,83455838,225605032,69534690,57359208,83484739,69534690]⟩,⟨[Bfr43,Bfr1,Bfr37,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr19,Bfr198,Bfr232],[6,124907826,145948374,446710146,30094428756,30648876,47214378,318143028,1001643462,1353630192,250454217,751147096,128922652,10216292,215555]⟩,⟨[Bfr43,Bfr1,Bfr36,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr49,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr238],[10,208179710,361760194,744516910,50157381260,51081460,78690630,89379781,243247290,(-54840154),318143028,2256050320,417423695,1162891304,133530784]⟩,⟨[Bfr43,Bfr1,Bfr37,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr19,Bfr244],[10,208179710,243247290,744516910,50157381260,51081460,78690630,89379781,(-54840154),318143028,2256050320,417423695,1162891304,605007484,133530784]⟩,⟨[Bfr43,Bfr1,Bfr3,Bfr15,Bfr5,Bfr247,Bfr49,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr35,Bfr248,Bfr249],[12,249815652,893420292,60188857512,61297752,90692411,477017915,(-88147769),418795867,2522139217,502180755,1506542265,185121167,7654935,2544642]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr37,Bfr3,Bfr15,Bfr5,Bfr61,Bfr96,Bfr54,Bfr98,Bfr35,Bfr248,Bfr250,Bfr86],[5,104089855,1422274479,160968960,372258455,25078690630,25540730,(-417423695),166940577,1088679845,605052841,39345315,772138173,417423695,605052841]⟩,⟨[Bfr43,Bfr1,Bfr36,Bfr3,Bfr15,Bfr5,Bfr247,Bfr49,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr35,Bfr94],[18,374723478,10220586,1340130438,90283286268,91946628,125418434,704906690,(-125418434),626069764,3793829008,751362651,2253441288,267061568,646665]⟩,⟨[Bfr43,Bfr1,Bfr36,Bfr3,Bfr15,Bfr5,Bfr7,Bfr49,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr83,Bfr251],[10,208179710,361760194,744516910,50157381260,51081460,78690630,243247290,78690630,318143028,2256050320,417423695,1162891304,89379781,267061568]⟩]
private theorem Bfrk12:FQ.allOk 14 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr43,Bfr34,Bfr37,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr95,Bfr60,Bfr61,Bfr54,Bfr252,Bfr253],[12,23985514,10793655,267135273,375531849,120439012776,60188857512,94428756,166554568,208646069,125376585,500561622,984729741,(-83277284),(-249815652)]⟩,⟨[Bfr43,Bfr34,Bfr37,Bfr3,Bfr4,Bfr5,Bfr6,Bfr74,Bfr39,Bfr95,Bfr60,Bfr61,Bfr54,Bfr254,Bfr12],[12,23985514,10793655,267135273,375531849,61297752,94428756,249815652,16200,208646069,125376585,500561622,984729741,(-83277284),60188857512]⟩,⟨[Bfr43,Bfr31,Bfr2,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr74,Bfr39,Bfr61,Bfr255,Bfr254,Bfr99,Bfr17],[6,140560949,170283610,196255929,250454217,30094428756,30648876,47214378,124907826,8100,41634742,167011327,(-41638642),41634742,220638826]⟩,⟨[Bfr43,Bfr37,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr74,Bfr39,Bfr60,Bfr61,Bfr54,Bfr254,Bfr100,Bfr19],[6,109719862,29244602,83442890,30094428756,30648876,47214378,124907826,8100,167011327,41634742,179395767,(-41638642),208646069,405299381]⟩,⟨[Bfr43,Bfr34,Bfr31,Bfr2,Bfr14,Bfr4,Bfr15,Bfr5,Bfr7,Bfr74,Bfr39,Bfr61,Bfr254,Bfr256,Bfr257],[2,634656332,100253924,403488102,148807062,297710444,10031476252,10216292,15738126,41635942,214228405,(-271756026),(-585148094),287494152,214225705]⟩,⟨[Bfr43,Bfr34,Bfr3,Bfr4,Bfr15,Bfr5,Bfr7,Bfr74,Bfr39,Bfr95,Bfr61,Bfr54,Bfr254,Bfr101,Bfr258],[2,21486393,138687090,10216292,10031476252,10216292,15738126,41635942,2700,95831384,303232278,478210937,181502978,19216583,73268447]⟩,⟨[Bfr43,Bfr37,Bfr3,Bfr4,Bfr15,Bfr5,Bfr7,Bfr74,Bfr39,Bfr49,Bfr95,Bfr61,Bfr54,Bfr254,Bfr259],[6,80077877,196255929,250454217,30094428756,30648876,47214378,124907826,8100,255026962,214225705,470086152,162656859,(-41638642),219805341]⟩,⟨[Bfr43,Bfr34,Bfr37,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr74,Bfr39,Bfr95,Bfr60,Bfr61,Bfr54,Bfr260],[12,23985514,10793655,267135273,375531849,120439012776,60188857512,94428756,166538368,166570768,208646069,125376585,500561622,984729741,83277284]⟩,⟨[Bfr43,Bfr1,Bfr31,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr39,Bfr46,Bfr49,Bfr61,Bfr56,Bfr261,Bfr262],[4,83271884,503004266,130837286,166969478,20062952504,20432584,31476252,83584590,83584590,297956082,(-41792195),33885050,166853874,208646069]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr31,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr46,Bfr61,Bfr56,Bfr261,Bfr62,Bfr83],[10,208179710,298340140,95328322,118447146,626069764,50157381260,51081460,78690630,417607544,(-208803522),(-4981446),(-208803522),208646069,315406]⟩,⟨[Bfr43,Bfr1,Bfr34,Bfr31,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr61,Bfr255,Bfr56,Bfr261,Bfr97,Bfr98],[6,124907826,179004084,182410946,446710146,30094428756,30648876,47214378,215555,375573698,626069764,(-1004700490),328359320,250454217,751147096]⟩,⟨[Bfr43,Bfr34,Bfr31,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr7,Bfr39,Bfr61,Bfr255,Bfr56,Bfr252,Bfr253],[6,179004084,98926207,196255929,250454217,30094428756,30648876,5579636,41634742,83277284,41634742,208646069,(-336822578),(-41638642),(-124907826)]⟩,⟨[Bfr43,Bfr34,Bfr31,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr7,Bfr74,Bfr39,Bfr61,Bfr255,Bfr56,Bfr254],[6,179004084,98926207,196255929,250454217,30094428756,30648876,5579636,41634742,124907826,8100,41634742,208646069,(-336822578),(-41638642)]⟩,⟨[Bfr43,Bfr34,Bfr31,Bfr3,Bfr4,Bfr15,Bfr5,Bfr6,Bfr74,Bfr39,Bfr61,Bfr255,Bfr56,Bfr261,Bfr260],[6,179004084,98926207,196255929,250454217,30094428756,30648876,47214378,83269184,83285384,41634742,208646069,(-336822578),41634742,41638642]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr44,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr54,Bfr47],[1,51471560,293101442,37577328,265547717,42811257,51354716,10065132254,5013777538,6888769,79336976,107687,294581036,79229289]⟩,⟨[Bfr273,Bfr1,Bfr31,Bfr115,Bfr3,Bfr52,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr274,Bfr54,Bfr51],[2,102943120,811668954,150311414,188331946,586202884,20130264508,10027555076,13777538,215374,215374,839223730,999999800,209798571]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr3,Bfr4,Bfr15,Bfr5,Bfr275,Bfr6,Bfr39,Bfr46,Bfr56,Bfr47],[1,51471560,293101442,37577328,42811257,51354716,5013777538,303124895,265547717,6888769,79336976,107687,294581036,79229289]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr3,Bfr15,Bfr5,Bfr6,Bfr39,Bfr46,Bfr56,Bfr276,Bfr50,Bfr51],[2,102943120,586202884,811668954,188331946,10027555076,75154356,13777538,215374,215374,999999800,736514298,839223730,209798571]⟩,⟨[Bfr273,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr6,Bfr39,Bfr46,Bfr49,Bfr53,Bfr274,Bfr56,Bfr281],[1,51471560,480990184,94165973,5013777538,37577178,6888769,107687,107687,75155707,79229289,419611865,424844193,368257149]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr53,Bfr227,Bfr54],[1,51471560,293101442,303125045,42811257,51354716,10065132254,5013777538,6888769,107687,107687,79229289,265547717,294581036]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr14,Bfr4,Bfr15,Bfr5,Bfr6,Bfr39,Bfr46,Bfr53,Bfr283,Bfr64,Bfr56],[2,102943120,586202884,179925203,368257149,10027555076,75154356,13777538,215374,215374,158458578,265547717,104770547,(-473028796)]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr37,Bfr4,Bfr5,Bfr38,Bfr275,Bfr6,Bfr39,Bfr46,Bfr283,Bfr72,Bfr47],[1,51471560,293101442,123336008,94165973,10245057457,5013777538,179925203,6888769,79336976,107687,42811257,160913336,79229289]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr37,Bfr3,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr53,Bfr72,Bfr287],[1,51471560,293101442,294581036,42811257,51354716,10065132254,5013777538,6888769,107687,107687,79229289,597706081,265547717]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr14,Bfr3,Bfr4,Bfr5,Bfr38,Bfr45,Bfr6,Bfr39,Bfr46,Bfr57,Bfr58],[2,102943120,586202884,75154656,160777170,102709432,20719426580,10027555076,589162072,13777538,107304513,215374,531095434,107089139]⟩,⟨[Bfr273,Bfr1,Bfr36,Bfr2,Bfr59,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr46,Bfr49,Bfr61,Bfr288],[1,51471560,155573738,1577902754,685203751,274105899,368271872,10065132254,5013777538,6888769,317024843,317024843,604815166,(-158458578),526745173]⟩,⟨[Bfr273,Bfr34,Bfr2,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr74,Bfr46,Bfr60,Bfr61,Bfr62,Bfr75,Bfr76],[24,6586381624,2713799440,2383128928,2713786240,241563174096,120330660912,165330456,1235317440,3683838004,964663020,(-1222968038),1290018917,258305018,131517270]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr2,Bfr59,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr46,Bfr60,Bfr61,Bfr62,Bfr83],[10,514715600,2658224004,1302953112,258305018,906868714,1302947612,100651322540,50137775380,68887690,1063267738,272790416,(-531095434),526745173,9777392]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr37,Bfr3,Bfr5,Bfr7,Bfr39,Bfr95,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr12],[6,308829360,858008104,41331714,564995838,225463068,41332614,4966937,449674412,1390355850,225463068,2958667686,629395713,1883220202,30082665228]⟩,⟨[Bfr273,Bfr1,Bfr2,Bfr3,Bfr15,Bfr5,Bfr6,Bfr39,Bfr95,Bfr61,Bfr255,Bfr97,Bfr98,Bfr99,Bfr100],[6,308829360,429515162,564995838,30082665228,225463068,41332614,4966937,1261180,944455522,632543686,629395713,1883220202,41332164,899339818]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr3,Bfr15,Bfr5,Bfr6,Bfr39,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr290],[6,308829360,970739638,71399820,564995838,30082665228,225463068,41332614,4966937,787869014,2517671190,2999999400,629395713,1883220202,154064148]⟩,⟨[Bfr273,Bfr1,Bfr31,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr61,Bfr54,Bfr97,Bfr98,Bfr101,Bfr291,Bfr100],[18,926488080,636327226,1694987514,90247995684,676389204,123997842,14900811,2825799486,5665651520,1888187139,5649660606,1392867404,2025412440,4727214084]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr15,Bfr5,Bfr7,Bfr39,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr272,Bfr244],[10,514715600,830447624,872773540,50137775380,375771780,68887690,158169699,(-155949516),825446192,4999999000,1048992855,2988808866,941659730,224837206]⟩]
private theorem Bfrk13:FQ.allOk 14 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr272,Bfr292,Bfr293],[9,463244040,1457188616,785496186,45123997842,338194602,61998921,1238169288,3945604086,4499999100,979187279,2937561837,847493757,98909882,70187419]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr272,Bfr83],[6,308829360,858008104,523664124,30082665228,225463068,41332614,449674412,1390355850,225463068,2999999400,629395713,1883220202,564995838,4966937]⟩,⟨[Bfr273,Bfr1,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr49,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr259,Bfr298],[8,411772480,753327784,40110220304,300617424,55110152,756072431,3051233376,2099303064,5754296950,948765824,1288864193,3110520148,1498062212,899339818]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr3,Bfr15,Bfr5,Bfr7,Bfr95,Bfr61,Bfr54,Bfr97,Bfr98,Bfr175,Bfr32,Bfr176],[10,514715600,1447678075,941659730,50137775380,375771780,266707454,1309803732,4186184776,4935532213,1044025918,3132077754,64466787,197819764,9933874]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr37,Bfr3,Bfr15,Bfr5,Bfr7,Bfr39,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr244],[10,514715600,830447624,68886190,941659730,50137775380,375771780,68887690,158169699,(-155949516),825446192,4931112810,1048992855,2988808866,224837206]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr37,Bfr3,Bfr15,Bfr5,Bfr247,Bfr61,Bfr96,Bfr54,Bfr97,Bfr98,Bfr35,Bfr83],[18,926488080,2124349900,573669554,1694987514,90247995684,676389204,325676570,(-325676570),1575738028,8426328646,1888187139,5649660606,449674412,14900811]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr39,Bfr95,Bfr60,Bfr61,Bfr54,Bfr252,Bfr253],[12,2669204714,322128186,450067167,937524009,120781587048,60165330456,82665228,415990904,526745173,321267417,1258968102,964833096,(-207995452),(-617658720)]⟩,⟨[Bfr273,Bfr34,Bfr2,Bfr59,Bfr14,Bfr4,Bfr5,Bfr38,Bfr6,Bfr74,Bfr39,Bfr60,Bfr61,Bfr254,Bfr257],[10,2658224004,1302953112,258305018,906868714,1302947612,100651322540,50137775380,68887690,514715600,532018203,272790416,(-531095434),(-1577983338),526745173]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr3,Bfr4,Bfr5,Bfr7,Bfr74,Bfr39,Bfr95,Bfr61,Bfr54,Bfr254,Bfr258,Bfr12],[6,1158625528,184131354,339532770,225463068,225463068,41332614,308829360,3163818,599983124,1841281986,2098147128,973155994,403932645,30082665228]⟩,⟨[Bfr273,Bfr34,Bfr4,Bfr5,Bfr6,Bfr74,Bfr39,Bfr95,Bfr60,Bfr61,Bfr54,Bfr254,Bfr258,Bfr307,Bfr12],[6,1077203906,82664328,225463068,41332614,308829360,3163818,595782232,241165755,1546180941,1704679068,710843954,305565630,155543241,30082665228]⟩,⟨[Bfr273,Bfr15,Bfr5,Bfr6,Bfr74,Bfr39,Bfr95,Bfr60,Bfr61,Bfr255,Bfr54,Bfr254,Bfr258,Bfr99,Bfr100],[2,10027555076,75154356,13777538,102943120,1054606,31809051,94165973,252041192,53904607,170714856,273687686,115632598,13777388,237002624]⟩,⟨[Bfr273,Bfr34,Bfr3,Bfr15,Bfr5,Bfr6,Bfr95,Bfr61,Bfr54,Bfr254,Bfr314,Bfr307,Bfr64,Bfr315,Bfr76],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[Bfr273,Bfr34,Bfr3,Bfr15,Bfr5,Bfr6,Bfr95,Bfr61,Bfr54,Bfr254,Bfr314,Bfr307,Bfr64,Bfr317,Bfr86],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[Bfr273,Bfr34,Bfr3,Bfr15,Bfr5,Bfr6,Bfr95,Bfr61,Bfr54,Bfr254,Bfr314,Bfr307,Bfr64,Bfr319,Bfr200],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[Bfr273,Bfr34,Bfr3,Bfr15,Bfr5,Bfr6,Bfr95,Bfr61,Bfr54,Bfr254,Bfr314,Bfr307,Bfr64,Bfr322,Bfr137],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[Bfr273,Bfr34,Bfr3,Bfr15,Bfr5,Bfr6,Bfr95,Bfr61,Bfr54,Bfr254,Bfr314,Bfr307,Bfr64,Bfr325,Bfr326],[3,2189435745,282497919,15041332614,112731534,20666307,419611865,629439882,1499999700,419069839,51471560,470951858,41332164,629395713,1257209517]⟩,⟨[Bfr273,Bfr34,Bfr14,Bfr15,Bfr5,Bfr6,Bfr74,Bfr95,Bfr60,Bfr61,Bfr54,Bfr254,Bfr307,Bfr64,Bfr327],[6,1022094354,693795588,30082665228,225463068,41332614,308829360,419626588,629395713,629484051,482416548,(-103997726),312508003,776459916,3163818]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr3,Bfr5,Bfr38,Bfr6,Bfr74,Bfr39,Bfr61,Bfr54,Bfr254,Bfr258,Bfr290,Bfr329],[6,182870624,2435006862,564995838,60390793524,30082665228,41332614,308829360,3163818,2517671190,2999999400,1574390842,629395713,2517671190,1575738028]⟩,⟨[Bfr273,Bfr3,Bfr4,Bfr15,Bfr5,Bfr7,Bfr74,Bfr39,Bfr49,Bfr61,Bfr54,Bfr254,Bfr258,Bfr291,Bfr100],[6,226796733,338199105,30082665228,225463068,41332614,308829360,3163818,265537054,491001022,369593073,672526562,291196608,562404445,1012072853]⟩,⟨[Bfr273,Bfr34,Bfr4,Bfr15,Bfr5,Bfr74,Bfr39,Bfr95,Bfr61,Bfr54,Bfr254,Bfr258,Bfr291,Bfr335,Bfr72],[6,1441569503,564995838,30082665228,225463068,308829360,3163818,317039149,822683676,740016048,67735274,64399875,128433771,41332614,353897739]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr2,Bfr14,Bfr4,Bfr15,Bfr5,Bfr74,Bfr39,Bfr254,Bfr336,Bfr335,Bfr337],[18,4744730522,1446994530,1070686560,822683676,2517671190,90247995684,676389204,926488080,9491454,(-1990617314),629484051,123997842,531095434]⟩,⟨[Bfr273,Bfr34,Bfr37,Bfr3,Bfr15,Bfr5,Bfr7,Bfr74,Bfr39,Bfr95,Bfr61,Bfr96,Bfr54,Bfr254,Bfr338],[6,858008104,41331714,564995838,30082665228,225463068,41332614,308829360,632559531,449674412,1390355850,225463068,2958667686,1574390842,629395713]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr14,Bfr4,Bfr5,Bfr38,Bfr7,Bfr74,Bfr39,Bfr95,Bfr60,Bfr61,Bfr54,Bfr260],[12,2586539486,239462958,532732395,854858781,120781587048,60165330456,82665228,409663268,422318540,526745173,403932645,1258968102,964833096,207995452]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr14,Bfr4,Bfr15,Bfr5,Bfr6,Bfr39,Bfr46,Bfr61,Bfr56,Bfr261,Bfr62],[10,514715600,2931014420,272790416,634078298,1575738028,50137775380,375771780,68887690,9777392,1063267738,(-531095434),(-1302953112),(-531095434),526745173]⟩,⟨[Bfr273,Bfr1,Bfr34,Bfr31,Bfr3,Bfr15,Bfr5,Bfr6,Bfr39,Bfr61,Bfr255,Bfr56,Bfr261,Bfr97,Bfr98],[6,308829360,1758608652,859268834,564995838,30082665228,225463068,41332614,4966937,941933162,1575738028,(-3302952712),941933162,629395713,1883220202]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr14,Bfr4,Bfr15,Bfr5,Bfr7,Bfr39,Bfr61,Bfr255,Bfr56,Bfr261,Bfr252,Bfr253],[6,1758608652,585070388,64399875,629395713,30082665228,225463068,41332614,207995452,102738878,526745173,(-1624564144),61406264,(-103997726),(-308829360)]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr14,Bfr4,Bfr15,Bfr5,Bfr7,Bfr74,Bfr39,Bfr61,Bfr255,Bfr56,Bfr261,Bfr254],[6,1758608652,585070388,64399875,629395713,30082665228,225463068,41332614,308829360,3163818,102738878,526745173,(-1624564144),61406264,(-103997726)]⟩,⟨[Bfr273,Bfr34,Bfr31,Bfr14,Bfr4,Bfr15,Bfr5,Bfr6,Bfr74,Bfr39,Bfr61,Bfr255,Bfr56,Bfr261,Bfr260],[6,1758608652,585070388,64399875,629395713,30082665228,225463068,41332614,204831634,211159270,102738878,526745173,(-1624564144),102738878,103997726]⟩]
private theorem Bfrk14:FQ.allOk 14 Bfrc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem planE256spread0x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨209198476,134746785,-249929761,83484739,62609566,-135876713,-83455838,7869063,20817971,106042699,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 0 ζ h.q.hc h.q.hv.1 h.bi h.so un yn ay ez erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 1 ζ h.q.hc h.q.hs h.b0 h.bi h.so h.pay.pole.1 un yn ezr d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 2 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.b0 h.bi h.so h.pay.pole.1 un av yn d0x0 d1x1 d1x2 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·rcases step53 r (2) with d4x0|d4x0
      ·rcases splitMultiple53 hwke (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.2 d0x0 d1x1 d1x2 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay ez az d0x0 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so h.pay.pole.1 un ez erz d0x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.so un ut ay hmin erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hmin ez kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (-1) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by omega) (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 0 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut uv yn hmin hg d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 1 ζ h.q.hc h.q.hi h.bi un ut uv ue yn hmin hg ie d1x0 d2x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 2 ζ h.q.hc h.q.hi h.q.hs h.bi h.so re un ut yn hmin hg d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 un yn hmin hg d0x0 d1x0 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut uv yn hmin hg hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 htri (by decide) (51) with d2x0|d2x0
    ·rcases step53 i (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 5 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 un ut yn hmin hg la high.eq d1x0 d2x0 d3x0
     ·rcases splitMultiple53 hkpe (by decide) (38) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 0 h.q.hv.1 h.q.ha h.b0 h.so hmin hg ie high.eq d2x0 d3x0 d4x0
      ·rcases splitMultiple53 h.hd (by decide) (16) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 6 ζ h.q.he.2 h.bi h.so un ut yn cm hg high.eq d0x0 d1x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq d1x0 d2x0 d5x0
    ·rcases splitMultiple53 hkpe (by decide) (39) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 7 ζ h.q.hc h.q.hi h.q.ha h.bi h.so un ut yn hg la d0x0 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 8 ζ h.q.he.2 h.q.hi h.bi h.so un ut ay cm hg high.eq d0x0 d1x0 d3x0 d4x0
      ·rcases splitMultiple53 hgap (by decide) (27) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so un ut yn hg high.eq d0x0 d1x0 d4x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (42) with d6x0|d6x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 10 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.so un ut yn cm hg high.eq d1x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq d5x0 d6x0 d7x0
        ·rcases splitMultiple53 h.hd (by decide) (17) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.he.2 d1x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 11 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so un ut yn hg la high.eq d1x0 d7x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 12 ζ h.q.hc h.q.he.1 h.bi un ay hmin ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn hmin lm high.eq d0x0 d1x0 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 14 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay hmin lm high.eq high.w5 d0x0 d1x0 d2x0 d3x1
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 w (342) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.he.1 h.q.hv.1 hmin hg ie lm d3x1 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 ie lm high.eq d2x0 d5x0 d6x0 d7x0 d8x0
          ·rcases splitMultiple53 hkpe (by decide) (57) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d9x0 d10x0
            ·rcases splitMultiple53 hrp (by decide) (-48) with d11x0|d11x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d11x0 d13x0
               ·rcases step53 p (1988) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d13x0 d14x0
                ·rcases step53 k (253) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d13x0 d15x0
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d15x0 d16x0
                  ·rcases splitMultiple53 hrp (by decide) (-53) with d17x0|d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d17x0 d18x0
                    ·rcases splitMultiple53 hrp (by decide) (-56) with d19x0|d19x0
                     ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d19x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d19x0 d21x0
                       ·rcases step53 k (293) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d22x0 d23x0
                         ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 5 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d23x0 d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hrp (by decide) (-64) with d26x0|d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 6 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d26x0 d28x0
                              ·rcases step53 p (2628) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d28x0 d29x0
                               ·rcases step53 k (333) with d30x0|d30x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 7 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d28x0 d30x0
                                ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d30x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d31x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.1 hg d5x0 d25x0 d26x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 2 h.q.he.1 hg d5x0 d18x0 d19x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 3 h.q.he.1 hg d5x0 d16x0 d17x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 4 h.q.he.1 hg d5x0 d10x0 d11x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 8 h.q.hv.1 hmin ie lm high.eq d1x0 d2x0 d3x1 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 21 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d4x0 d7x0 d8x0
          ·rcases step53 w (364) with d9x0|d9x0
           ·rcases splitMultiple53 hgap (by decide) (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 ay hg high.eq d3x1 d4x0 d6x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x1 d9x0 d10x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 9 h.q.hv.1 h.q.hv.2 ay ie high.eq high.w5 d2x0 d4x0 d9x0 d10x0
            ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
             ·rcases step53 k (239) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 10 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d10x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 22 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d12x0 d13x0
               ·rcases splitMultiple53 hrp (by decide) (-51) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d14x0 d15x0
                 ·rcases splitMultiple53 hgap (by decide) (53) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 hg high.eq d6x0 d11x0 d15x0 d16x0
                  ·rcases splitMultiple53 hkpe (by decide) (68) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 11 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d16x0 d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d16x0 d18x0
                    ·rcases step53 p (2187) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d18x0 d19x0
                     ·rcases step53 k (279) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 12 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d18x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d20x0 d21x0
                       ·rcases splitMultiple53 hkpe (by decide) (74) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 13 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d11x0 d22x0 d23x0
                         ·rcases splitMultiple53 hgap (by decide) (61) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 hg high.eq d6x0 d11x0 d23x0 d24x0
                          ·rcases splitMultiple53 hkpe (by decide) (78) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 14 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d24x0 d25x0
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 8 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d24x0 d26x0
                            ·rcases step53 p (2507) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d26x0 d27x0
                             ·rcases step53 w (513) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 9 h.q.hv.1 hg ie lm d3x1 d6x0 d26x0 d28x0
                              ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 10 h.q.hv.1 h.q.hv.2 lm high.eq d2x0 d11x0 d28x0 d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 25 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d6x0 d11x0 d29x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 5 hg d6x0 d11x0 d13x0 d14x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 ay high.eq d3x1 d4x0 d6x0 d11x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.1 ay high.eq d3x1 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (41) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 26 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 15 h.q.hv.1 ya ie lm high.w5 d2x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (42) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 27 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 16 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d6x0 d8x0
        ·rcases splitMultiple53 hrp (by decide) (-45) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 28 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un high.eq high.w5 d0x0 d2x0 d4x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 30 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 31 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 htri (by decide) (2) with d5x0|d5x0
       ·rcases step53 e (0) with d6x0|d6x0
        ·rcases step53 w (342) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.he.1 h.q.hv.1 hmin hg ie lm d3x1 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 ie lm high.eq d2x0 d5x0 d6x0 d7x0 d8x0
          ·rcases splitMultiple53 hkpe (by decide) (57) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d9x0 d10x0
            ·rcases splitMultiple53 hrp (by decide) (-48) with d11x0|d11x0
             ·rcases splitMultiple53 hkpe (by decide) (61) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d11x0 d13x0
               ·rcases step53 p (1988) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d13x0 d14x0
                ·rcases step53 k (253) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d13x0 d15x0
                 ·rcases splitMultiple53 h.hd (by decide) (19) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d15x0 d16x0
                  ·rcases splitMultiple53 hrp (by decide) (-53) with d17x0|d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d17x0 d18x0
                    ·rcases splitMultiple53 hrp (by decide) (-56) with d19x0|d19x0
                     ·rcases splitMultiple53 hkpe (by decide) (71) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 3 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d19x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d19x0 d21x0
                       ·rcases step53 k (293) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d22x0 d23x0
                         ·rcases splitMultiple53 hkpe (by decide) (77) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 5 h.q.he.1 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d23x0 d24x0
                          ·rcases splitMultiple53 h.hd (by decide) (23) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d2x0 d5x0 d6x0 d24x0 d25x0
                           ·rcases splitMultiple53 hrp (by decide) (-64) with d26x0|d26x0
                            ·rcases splitMultiple53 hkpe (by decide) (81) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 6 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d26x0 d27x0
                             ·rcases splitMultiple53 h.hd (by decide) (24) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.hv.1 ie lm high.eq d2x0 d3x1 d6x0 d26x0 d28x0
                              ·rcases step53 p (2628) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 4 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x3 d5x0 d6x0 d28x0 d29x0
                               ·rcases step53 k (333) with d30x0|d30x0
                                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 7 h.q.hv.1 ie lm high.eq d1x0 d2x0 d6x0 d28x0 d30x0
                                ·rcases splitMultiple53 h.hd (by decide) (25) with d31x0|d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d5x0 d6x0 d30x0 d31x0
                                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d31x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.1 hg d5x0 d25x0 d26x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 2 h.q.he.1 hg d5x0 d18x0 d19x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 3 h.q.he.1 hg d5x0 d16x0 d17x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 4 h.q.he.1 hg d5x0 d10x0 d11x0
        ·rcases splitMultiple53 hkpe (by decide) (54) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 8 h.q.hv.1 hmin ie lm high.eq d1x0 d2x0 d3x1 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 21 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d4x0 d7x0 d8x0
          ·rcases step53 w (364) with d9x0|d9x0
           ·rcases splitMultiple53 hgap (by decide) (45) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 ay hg high.eq d3x1 d4x0 d6x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.hv.1 h.q.hv.2 ie lm high.eq d3x1 d9x0 d10x0
           ·rcases splitMultiple53 h.hd (by decide) (17) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 9 h.q.hv.1 h.q.hv.2 ay ie high.eq high.w5 d2x0 d4x0 d9x0 d10x0
            ·rcases splitMultiple53 htri (by decide) (1) with d11x0|d11x0
             ·rcases step53 k (239) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 10 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d10x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 22 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d12x0 d13x0
               ·rcases splitMultiple53 hrp (by decide) (-51) with d14x0|d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d14x0 d15x0
                 ·rcases splitMultiple53 hgap (by decide) (53) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 hg high.eq d6x0 d11x0 d15x0 d16x0
                  ·rcases splitMultiple53 hkpe (by decide) (68) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 11 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d16x0 d17x0
                   ·rcases splitMultiple53 h.hd (by decide) (20) with d18x0|d18x0
                    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 7 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d16x0 d18x0
                    ·rcases step53 p (2187) with d19x0|d19x0
                     ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 5 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d18x0 d19x0
                     ·rcases step53 k (279) with d20x0|d20x0
                      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 12 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d18x0 d20x0
                      ·rcases splitMultiple53 h.hd (by decide) (21) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d3x2 d6x0 d11x0 d20x0 d21x0
                       ·rcases splitMultiple53 hkpe (by decide) (74) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 13 h.q.hv.1 ie lm high.eq d1x0 d2x0 d3x1 d6x0 d21x0 d22x0
                        ·rcases splitMultiple53 h.hd (by decide) (22) with d23x0|d23x0
                         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 24 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d2x0 d11x0 d22x0 d23x0
                         ·rcases splitMultiple53 hgap (by decide) (61) with d24x0|d24x0
                          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 hg high.eq d6x0 d11x0 d23x0 d24x0
                          ·rcases splitMultiple53 hkpe (by decide) (78) with d25x0|d25x0
                           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 14 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x1 d24x0 d25x0
                           ·rcases splitMultiple53 h.hd (by decide) (23) with d26x0|d26x0
                            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 8 h.q.hv.1 h.q.hv.2 ie lm high.eq d2x0 d3x1 d24x0 d26x0
                            ·rcases step53 p (2507) with d27x0|d27x0
                             ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 6 h.q.hv.1 h.q.hv.2 ie lm high.eq d1x0 d2x0 d3x3 d11x0 d26x0 d27x0
                             ·rcases step53 w (513) with d28x0|d28x0
                              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 9 h.q.hv.1 hg ie lm d3x1 d6x0 d26x0 d28x0
                              ·rcases splitMultiple53 h.hd (by decide) (24) with d29x0|d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 10 h.q.hv.1 h.q.hv.2 lm high.eq d2x0 d11x0 d28x0 d29x0
                               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 25 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d6x0 d11x0 d29x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 5 hg d6x0 d11x0 d13x0 d14x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 ay high.eq d3x1 d4x0 d6x0 d11x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.1 ay high.eq d3x1 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (41) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 26 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay hmin ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 h.hd (by decide) (16) with d6x0|d6x0
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 15 h.q.hv.1 ya ie lm high.w5 d2x0 d4x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 hgap (by decide) (42) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 27 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 16 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d6x0 d8x0
        ·rcases splitMultiple53 hrp (by decide) (-45) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (58) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 28 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (17) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 29 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un high.eq high.w5 d0x0 d2x0 d4x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 30 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk12 31 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 0 ζ h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hmin lm la high.eq d0x0 d2x0 d2x1
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 1 ζ h.q.he.2 h.q.hv.2 h.bi h.so un yn cm hmin lm la high.eq d0x0 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 2 ζ h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un yn cm hmin high.eq high.w2 d2x0 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 3 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un yn cm hmin la high.eq d0x0 d2x0 d3x2 d4x0
     ·rcases splitMultiple53 hb0 (by omega) (7) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un ay cm hmin high.eq d2x0 d3x2 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 5 ζ h.q.he.2 h.bi h.so h.pay.pole.1 un ay cm hmin lm high.eq d0x0 d2x0 d3x1 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 6 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un ay cm hmin ie lm high.eq d0x0 d2x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 6 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 un ay cm hmin ie lm high.eq d0x0 d2x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 7 ζ h.q.he.2 h.q.hv.2 h.bi h.so un ut yn cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hgap (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 8 ζ h.q.hc h.q.hi h.bi h.so h.pay.pole.1 un yn hmin hg ie high.eq d0x0 d0x1 d2x0
    ·rcases splitMultiple53 hkpe (by decide) (40) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.he.2 hg high.eq d0x1 d0x3 d1x0 d2x0 d3x0
     ·rcases splitMultiple53 h.hd (by decide) (16) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 h.q.he.2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn hg high.eq d0x0 d0x1 d1x0 d4x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ay hmin high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 11 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn ay hmin high.eq high.w2 d0x0 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 12 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn ay cm hmin high.eq high.w2 d0x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 13 ζ h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un yn cm hmin high.eq high.w2 d0x0 d0x1 d2x1
theorem planE256spread1x66 {P:ℤ} (hp0:256≤P):EvenRules53 P ⟨500000450,405834477,-499999900,209798571,158458578,-293101492,-209813294,6888769,51471560,50,0,5000000000,107687,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 6 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 e (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 7 ζ h.q.hc h.q.hs h.b0 h.bi h.so h.pay.pole.1 un yn erz kz d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 8 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·rcases step53 b (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.q.hi h.q.hv.1 h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay ez d0x0 d1x1 d1x2 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut ay hmin erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn hmin kz kwz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  rcases splitMultiple53 hb0 (by omega) (0) with d0x0|d0x0
  ·rcases step53 w (0) with d1x0|d1x0
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases splitMultiple53 hb0 (by omega) (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hK h.bi h.so un ut yn hmin hg d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 15 ζ h.q.hc h.q.hi h.q.hr h.bi re un ut yn hmin hg d1x0 d2x0 d3x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un uk yn hmin hg d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 17 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hmin hg d2x0 d2x2 d3x0 d4x0
     ·rcases splitMultiple53 hwke (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.he.2 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn hmin hg ie d0x0 d1x0 d2x0 d4x0
   ·rcases step53 i (0) with d2x0|d2x0
    ·rcases step53 k (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.hv.1 h.b0 h.so d1x0 d2x0 d3x0
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so un ut yn hmin hg d0x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 20 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pole.1 un yn hmin hg d0x0 d1x0 d2x0 d4x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by omega) (-1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 21 ζ h.q.hc h.q.he.2 h.q.hv.2 h.so un ut uk yn hmin hg d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 11 h.q.hv.1 h.q.hv.2 h.b0 h.so re ie d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 22 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hmin hg d0x0 d2x0 d3x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 23 ζ h.q.hc h.q.he.2 h.b0 h.bi h.so un ut uv yn hmin hg hw d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  have hmin:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·rcases splitMultiple53 hkpe (by decide) (38) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 24 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.ha h.b0 h.so un ut yn hmin hg ie high.eq d2x0
    ·rcases splitMultiple53 h.hd (by decide) (16) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 25 ζ h.q.he.2 h.q.hv.1 h.b0 h.so un ut yn cm hg la high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn hg la high.eq d1x0 d3x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 27 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ay hmin lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 28 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn hmin lm high.eq high.w2 d1x0 d2x0 d3x1 d3x2
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hmin lm high.eq d0x0 d1x0 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay hmin high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases step53 b (0) with d5x0|d5x0
       ·rcases splitMultiple53 hgap (by decide) (42) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk13 31 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases splitMultiple53 hkpe (by decide) (55) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d7x0
         ·rcases splitMultiple53 h.hd (by decide) (16) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 12 h.q.he.2 lm high.w5 d0x0 d2x0 d3x1 d4x1 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d8x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 6 h.q.he.2 h.bi d0x0 d3x1 d5x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (42) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (55) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 7 h.q.hv.1 h.q.hv.2 ya ie lm high.w5 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d4x0|d4x0
      ·rcases splitMultiple53 hkpe (by decide) (54) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ay hmin ie lm high.eq d0x0 d1x0 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 3 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0
      ·rcases splitMultiple53 hgap (by decide) (42) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay hmin high.eq high.w5 d0x0 d1x0 d2x0 d5x0
       ·rcases splitMultiple53 hkpe (by decide) (55) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 7 h.q.hv.1 h.q.hv.2 ya ie lm high.w5 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases splitMultiple53 h.hd (by decide) (16) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya lm high.w5 d2x0 d4x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 5 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d7x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 6 ζ h.q.he.2 h.q.hi h.b0 h.so un ut yn hmin lm la high.eq d0x0 d2x0 d2x1
    ·rcases splitMultiple53 hb0 (by omega) (7) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 7 ζ h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so un ut yn cm hmin la high.eq d2x0 d3x0
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 8 ζ h.q.he.2 h.q.hi h.bi h.so un ay cm hmin lm high.eq d0x0 d2x0 d3x0 d4x0
      ·rcases splitMultiple53 htri (by decide) (0) with d5x0|d5x0
       ·rcases h.mains60 high.toHigh53 with ⟨d6x0,d6x1⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 9 ζ h.q.he.2 h.so un yn cm hmin lm la high.eq d0x0 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 10 ζ h.pay.pole.1 un yn cm hmin lm la high.eq high.w2 d0x0 d2x0 d3x0 d6x1 d6x2
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitMultiple53 hkpe (by decide) (128) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 8 h.q.hi h.q.hv.1 h.q.ha h.b0 hmin lm la d2x0 d3x0 d6x1 d8x0
          ·rcases splitMultiple53 h.hd (by decide) (16) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 11 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d8x0 d9x0
           ·rcases splitMultiple53 hkpe (by decide) (136) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 9 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d9x0 d10x0
            ·rcases splitMultiple53 h.hd (by decide) (17) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 12 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d10x0 d11x0
             ·rcases splitMultiple53 hkpe (by decide) (144) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 10 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d11x0 d12x0
              ·rcases splitMultiple53 h.hd (by decide) (18) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 13 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d12x0 d13x0
               ·rcases splitMultiple53 hkpe (by decide) (152) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 11 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d13x0 d14x0
                ·rcases splitMultiple53 h.hd (by decide) (19) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 14 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d14x0 d15x0
                 ·rcases splitMultiple53 hkpe (by decide) (160) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 12 h.q.hi h.q.hv.1 h.q.ha h.b0 lm la d2x0 d3x0 d6x1 d15x0 d16x0
                  ·rcases splitMultiple53 h.hd (by decide) (20) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 15 ζ h.q.he.2 h.bi h.pay.pole.1 un yn lm high.eq d0x0 d2x0 d2x1 d5x0 d7x0 d16x0 d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 16 ζ h.q.he.2 h.b0 h.pay.pole.1 un yn cm lm la high.eq d0x0 d2x0 d5x0 d7x0 d17x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 1 h.q.he.2 d0x0 d6x1 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 ie lm high.eq d4x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 ie lm high.eq d4x0 d6x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 17 ζ h.q.he.2 h.q.hi h.bi un ut yn cm hmin high.eq d0x0 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 18 ζ h.bi h.so h.pay.pole.1 un ay cm hmin ie high.eq d0x0 d2x0 d3x0 d4x1 d4x2
      ·rcases splitMultiple53 hb0 (by omega) (8) with d5x0|d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d4x1 d6x0
        ·rcases splitMultiple53 htri (by decide) (1) with d7x0|d7x0
         ·rcases step53 i (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.he.2 lm d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 19 ζ h.q.he.2 h.so h.pay.pole.1 un cm hmin lm high.eq d0x0 d2x0 d3x0 d4x1 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 20 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pole.1 un cm hmin d2x0 d5x0 d6x0 d7x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 21 ζ h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 un ay cm hmin lm high.eq high.w5 d0x0 d2x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 22 ζ h.q.he.2 h.q.hi h.b0 h.so un ut ay cm hmin lm la high.eq d0x0 d2x1
  ·rcases splitMultiple53 hb0 (by omega) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 23 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn hmin hg high.eq d0x0 d0x1 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 24 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un yn hmin high.eq high.w2 d0x0 d0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un ay hmin high.eq high.w2 d0x0 d0x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 26 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un ay cm hmin high.eq high.w2 d0x0 d0x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk14 27 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pole.1 un yn cm hmin high.eq high.w2 d0x0 d0x1 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE256Cert0x66
