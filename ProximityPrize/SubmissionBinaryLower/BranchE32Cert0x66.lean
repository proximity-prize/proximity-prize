import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsBranchE32Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-119017821) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr8:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr15:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr17:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr18:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr20:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr21:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr22:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr23:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr24:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr25:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr26:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr27:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr29:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr30:FQ.R:=.le (.k 32) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr31:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr32:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr33:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-119017821) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 91115891 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr36:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def fr37:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr38:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def fr39:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr40:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr42:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def fr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 1))
private noncomputable def fr44:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr45:FQ.R:=.le (.v 7) (.k 38)
private noncomputable def fr46:FQ.R:=.le (.mul 32 (.add (.k 1) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr47:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.k 2))
private noncomputable def fr48:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 7)
private noncomputable def fr49:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr50:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr51:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr52:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 32 (.k 2))
private noncomputable def fr53:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 6)
private noncomputable def fr54:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr55:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def fr56:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr57:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 12))
private noncomputable def fr59:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr60:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 2)
private noncomputable def fr61:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr62:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def fr63:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr64:FQ.R:=.le (.mul 2 (.add (.k 12) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr65:FQ.R:=.eq (.v 12) (.mul 2 (.k 32))
private noncomputable def fr66:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def fr67:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr68:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr69:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr70:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 32 (.k 2))
private noncomputable def fr71:FQ.R:=.eq (.v 7) (.mul 3 (.k 32))
private noncomputable def fr72:FQ.R:=.le (.mul 4 (.k 32)) (.v 7)
private noncomputable def fr73:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr74:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr75:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr76:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr77:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr78:FQ.R:=.le (.v 3) (.k 19)
private noncomputable def fr79:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 13))
private noncomputable def fr80:FQ.R:=.le (.add (.k 19) (.k 1)) (.v 3)
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr82:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr83:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr84:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr85:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr86:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def fr87:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr88:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr90:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr91:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr93:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr94:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr95:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr97:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 10))
private noncomputable def fr98:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr99:FQ.R:=.eq (.v 6) (.k 32)
private noncomputable def fr100:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr101:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr103:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr104:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr105:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr107:FQ.R:=.le (.v 8) (.mul 4 (.k 0))
private noncomputable def fr108:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr109:FQ.R:=.le (.v 5) (.mul 4 (.k 0))
private noncomputable def fr110:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def fr111:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 0)
private noncomputable def fr112:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr113:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr114:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def fr115:FQ.R:=.le (.k 2) (.v 5)
private noncomputable def fr116:FQ.R:=.le (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5))
private noncomputable def fr117:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 11))
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr119:FQ.R:=.le (.v 0) (.mul 4 (.k 0))
private noncomputable def fr120:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 8)
private noncomputable def fr121:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr122:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr123:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr124:FQ.R:=.le (.mul 32 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr125:FQ.R:=.eq (.v 7) (.k 32)
private noncomputable def fr126:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr127:FQ.R:=.le (.v 2) (.k 26)
private noncomputable def fr128:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 13))
private noncomputable def fr129:FQ.R:=.le (.v 8) (.k 3)
private noncomputable def fr130:FQ.R:=.le (.v 13) (.k 53)
private noncomputable def fr131:FQ.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fr132:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr133:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr134:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 0)
private noncomputable def fr135:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 1))
private noncomputable def fr136:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 4)
private noncomputable def fr137:FQ.R:=.le (.v 2) (.k 23)
private noncomputable def fr138:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr139:FQ.R:=.le (.add (.k 23) (.k 1)) (.v 0)
private noncomputable def fr140:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 11))
private noncomputable def fr141:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 7 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def fr142:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 4)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr144:FQ.R:=.le (.v 5) (.mul 4 (.k 1))
private noncomputable def fr145:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 8)
private noncomputable def fr146:FQ.R:=.le (.v 3) (.k 26)
private noncomputable def fr147:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fr149:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr150:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 0))
private noncomputable def fr151:FQ.R:=.eq (.v 5) (.k 32)
private noncomputable def fr152:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr153:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 1))
private noncomputable def fr154:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr155:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr156:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr158:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 7 (.v 0))) (.mul 2 (.v 6)))
private noncomputable def fr159:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr160:FQ.R:=.le (.v 2) (.k 27)
private noncomputable def fr161:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 3)
private noncomputable def fr162:FQ.R:=.le (.v 3) (.mul 4 (.k 1))
private noncomputable def fr163:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 0)
private noncomputable def fr164:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 3))
private noncomputable def fr165:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr166:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr167:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 5)
private noncomputable def fr168:FQ.R:=.le (.v 2) (.k 25)
private noncomputable def fr169:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr170:FQ.R:=.le (.add (.k 25) (.k 1)) (.v 4)
private noncomputable def fr171:FQ.R:=.le (.v 8) (.mul 4 (.k 2))
private noncomputable def fr172:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 0)
private noncomputable def fr173:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr174:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 8)
private noncomputable def fr175:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr176:FQ.R:=.le (.v 3) (.k 27)
private noncomputable def fr177:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 7))
private noncomputable def fr178:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr179:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr180:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr181:FQ.R:=.eq (.v 12) (.mul 3 (.k 32))
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def fr183:FQ.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fr184:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 184007914 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr185:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 184007914 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 91115891 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def fr186:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr187:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def fr188:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def fr189:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 242476704 (.sub (.v 0) (.v 1))) (.mul 121227999 (.v 1))) (.mul (-153895556) (.v 2))) (.mul 63818651 (.v 3))) (.mul 42353644 (.sub (.v 4) (.v 5)))) (.mul (-74781788) (.v 6))) (.mul (-61741178) (.sub (.v 7) (.v 5)))) (.mul 1846465 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 17310661 (.v 11))) (.mul 91115891 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr110,fr111],[1,1]⟩,⟨[fr112,fr74],[1,1]⟩,⟨[fr74,fr119],[1,1]⟩,⟨[fr74,fr187],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr73,fr74,fr75],[1,1,1]⟩,⟨[fr73,fr134,fr135],[1,1,1]⟩,⟨[fr138,fr139,fr140],[1,1,1]⟩,⟨[fr73,fr111,fr135],[1,1,1]⟩,⟨[fr73,fr135,fr111],[1,1,1]⟩,⟨[fr73,fr163,fr164],[1,1,1]⟩,⟨[fr73,fr172,fr173],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr13,fr95,fr132,fr87],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr59,fr60,fr61,fr62,fr63,fr64],[1,1,1,2,1,1]⟩,⟨[fr3,fr59,fr62,fr152,fr154,fr162],[4,1,2,1,3,2]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr61,fr34,fr93,fr94,fr95,fr96,fr97],[19,6,8,2,3,3,12]⟩,⟨[fr61,fr93,fr94,fr95,fr96,fr136,fr137],[7,8,2,3,3,6,12]⟩,⟨[fr61,fr93,fr94,fr95,fr96,fr142,fr117],[19,8,2,3,3,6,12]⟩,⟨[fr3,fr149,fr150,fr151,fr152,fr153,fr154],[4,2,1,2,1,2,3]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr13,fr98,fr99,fr95,fr100,fr96,fr101,fr102],[8,3,6,4,6,1,3,9]⟩,⟨[fr3,fr103,fr104,fr98,fr100,fr105],[3,3,1,2,1,2]⟩,⟨[fr3,fr103,fr104,fr98,fr109,fr105],[3,3,1,2,1,2]⟩,⟨[fr3,fr114,fr103,fr98,fr115,fr116,fr105,fr117],[12,2,8,(-1),2,4,3,3]⟩,⟨[fr13,fr98,fr99,fr95,fr101,fr96,fr143,fr144],[8,3,6,4,3,1,9,6]⟩,⟨[fr3,fr165,fr114,fr103,fr98,fr166,fr167,fr168],[5,3,6,2,(-5),1,5,9]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr2,fr57,fr28,fr3,fr67,fr68,fr69,fr70,fr71],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[fr2,fr57,fr28,fr3,fr67,fr68,fr69,fr70,fr72],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[fr121,fr122,fr123,fr124,fr125,fr95,fr126,fr127],[7,2,6,3,4,3,3,6]⟩,⟨[fr3,fr155,fr124,fr125,fr156,fr157,fr158,fr159,fr160],[14,14,5,8,4,2,2,12,10]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr2,fr3,fr49,fr50,fr51,fr52,fr53,fr54,fr55,fr56],[7,1,1,3,2,1,5,2,4,3]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,69242644,373307076,45453694,467667500,62781014,62778416,1299,7384561,299127152,7384561,(-129712576),20014771720]⟩,⟨[fr0,fr1,fr13,fr2,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,17310661,89837492,30545755,121248705,5003692930,165258180,1846465,74781788,31390507,(-32428144),125559829]⟩,⟨[fr0,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,17310661,751219491,121248705,5003692930,15694604,1846465,209260438,87991027,176832294,1846465,328023778,222469677]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[1,17310661,32428144,62743791,30347193,118763340,32832558,5003692930,15694604,1846465,25215690,1846465,17137954]⟩,⟨[fr0,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,103863966,469053226,656047556,71444674,30022157580,94167624,22440265,448690728,67893959,(-194568864),45453694,11361475]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr9,fr24,fr27],[5,86553305,162140720,416546679,100322103,559540792,147024836,25018464650,78473020,25043583,211768220,25043583,34275908]⟩,⟨[fr0,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,34621322,2598,186653538,22725548,233833750,31389208,20046160928,10007385860,3692930,149566174,3692930,32429443]⟩,⟨[fr0,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr31,fr32],[1,17310661,74781788,93326769,15055704,116916875,19387534,10023080464,5003692930,1846465,67397227,21176822]⟩,⟨[fr184,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,69242644,233796136,45453694,233792340,62781014,62778416,1299,7384561,299127152,7384561,(-129712576),20014771720]⟩,⟨[fr184,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,17310661,2165990,92003482,62779915,5003692930,169590160,1846465,76947778,29224517,(-34594134),125559829]⟩,⟨[fr184,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,17310661,365529016,62779915,5003692930,15694604,1846465,92322858,87991027,59894714,1846465,152617408,105532097]⟩,⟨[fr184,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[1,17310661,32428144,27866056,30347193,60294550,32832558,5003692930,15694604,1846465,25215690,1846465,17137954]⟩,⟨[fr184,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,103863966,259786816,305234816,71444674,30022157580,94167624,22440265,448690728,67893959,(-194568864),45453694,11361475]⟩,⟨[fr184,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr11,fr24,fr27],[5,86553305,373908940,157450716,142675747,224843198,231732124,25018464650,78473020,67397227,211768220,67397227,76629552]⟩,⟨[fr184,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,34621322,2598,116898068,22725548,116896170,31389208,20046160928,10007385860,3692930,149566174,3692930,32429443]⟩,⟨[fr184,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr31,fr32],[1,17310661,74781788,58449034,15055704,58448085,19387534,10023080464,5003692930,1846465,67397227,21176822]⟩,⟨[fr188,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12],[4,69242644,233796136,45453694,467667500,62781014,62778416,1299,7384561,299127152,7384561,(-129712576),20014771720]⟩,⟨[fr188,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr15,fr16,fr11,fr17],[1,17310661,2165990,92003482,121248705,5003692930,169590160,1846465,76947778,29224517,(-34594134),125559829]⟩,⟨[fr188,fr1,fr2,fr5,fr14,fr6,fr8,fr18,fr9,fr11,fr19,fr20,fr21],[1,17310661,716341756,121248705,5003692930,15694604,1846465,209260438,87991027,176832294,1846465,328023778,222469677]⟩,⟨[fr188,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr9,fr19,fr23],[1,17310661,32428144,27866056,30347193,118763340,32832558,5003692930,15694604,1846465,25215690,1846465,17137954]⟩,⟨[fr188,fr1,fr2,fr4,fr5,fr14,fr6,fr8,fr9,fr10,fr11,fr24,fr25],[6,103863966,259786816,656047556,71444674,30022157580,94167624,22440265,448690728,67893959,(-194568864),45453694,11361475]⟩,⟨[fr188,fr1,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr26,fr9,fr24,fr27],[5,86553305,162140720,242158004,100322103,559540792,147024836,25018464650,78473020,25043583,211768220,25043583,34275908]⟩,⟨[fr188,fr1,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr8,fr9,fr10,fr30],[2,34621322,2598,116898068,22725548,233833750,31389208,20046160928,10007385860,3692930,149566174,3692930,32429443]⟩,⟨[fr188,fr1,fr22,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr31,fr32],[1,17310661,74781788,58449034,15055704,116916875,19387534,10023080464,5003692930,1846465,67397227,21176822]⟩]
private theorem frk8:FQ.allOk 12 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr33,fr1,fr28,fr13,fr34,fr35,fr4,fr5,fr6,fr29,fr7,fr36,fr37],[8,138485288,130672824,203381002,91554851,8619481,731953998,238035642,80184643712,40029543440,14771720,400,238654820]⟩,⟨[fr33,fr22,fr2,fr5,fr6,fr29,fr7,fr38,fr36,fr39,fr40,fr41,fr42,fr43],[6,18444822,1701144408,320047546,60138482784,30022157580,11078790,103863966,511308950,320171782,203722342,614228348,(-203722342),332313935]⟩,⟨[fr33,fr28,fr13,fr4,fr6,fr29,fr44,fr7,fr38,fr36,fr39,fr42,fr45,fr46],[2,6977154,268147050,242497410,20683194698,10007385860,212344590,3692930,34621322,459310602,25691052,(-212344590),463464248,63818651]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr38,fr36,fr42,fr47,fr48,fr12],[2,32668206,194039398,26418478,160897128,108018760,31389208,3692930,34621322,27235562,3692930,44200109,76629552,10007385860]⟩,⟨[fr33,fr1,fr22,fr2,fr57,fr5,fr6,fr29,fr7,fr36,fr40,fr42,fr47,fr58],[2,34621322,1795738,259933962,4352536,4311124,20046160928,10007385860,3692930,238186386,119093143,(-119093143),59585616,153557087]⟩,⟨[fr33,fr22,fr2,fr5,fr6,fr29,fr7,fr39,fr40,fr41,fr42,fr47,fr65,fr66],[6,18444822,1701144408,320047546,60138482784,30022157580,11078790,320171782,203722342,614228348,(-203722342),332313935,(-511308950),(-103863966)]⟩,⟨[fr33,fr2,fr4,fr5,fr14,fr6,fr38,fr36,fr39,fr42,fr47,fr76,fr77,fr78],[4,689761944,209870616,275124204,20014771720,62778416,69242644,266816912,65336412,(-98787034),35313771,98787034,7385860,224346262]⟩,⟨[fr33,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr42,fr47,fr76,fr77,fr79,fr80],[16,987505416,2451413412,476071284,80059086880,251113664,276970576,704187764,(-213608194),362697879,213608194,29543440,261345648,794351606]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr42,fr47,fr81,fr25],[6,319352627,221128862,259750100,753433383,233808947,30022157580,94167624,51932133,103863966,51932133,42352994,221348009,40853343]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr47,fr81,fr27],[6,232799072,290371706,225128678,701501250,251119658,30022157580,94167624,103863966,103864266,59663705,134794454,11078790]⟩,⟨[fr33,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr36,fr42,fr47,fr82],[2,273850002,347298502,179677582,237526680,184648312,10007385860,31389208,3692930,34621322,333753770,(-149566174),120829661,153259104]⟩,⟨[fr33,fr1,fr28,fr4,fr6,fr8,fr39,fr83,fr42,fr84,fr85,fr86,fr87,fr12],[6,103863966,361908364,727492230,94167624,11078790,14912190,90480688,282520854,94167624,191455953,579789152,699194736,30022157580]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr88,fr12],[6,103863966,329736742,32171622,727492230,94167624,11078790,231732124,753358974,191455953,579789152,714106926,58162602,30022157580]⟩,⟨[fr33,fr1,fr89,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr90,fr91],[2,34621322,37355902,242497410,10007385860,31389208,3692930,80818666,228109877,63818651,132944990,238035642,23009781,90477091]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr88,fr90,fr92],[4,69242644,484911996,484994820,20014771720,62778416,7385860,254173089,127637302,508345978,476071284,6106862,248066227,182729815]⟩,⟨[fr33,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr42,fr106,fr85,fr86,fr107,fr12],[6,103863966,98004618,263903746,1139750066,727492230,94167624,11078790,289894726,463464248,191455953,579789152,289894726,30022157580]⟩,⟨[fr33,fr1,fr2,fr4,fr14,fr6,fr7,fr83,fr42,fr106,fr85,fr86,fr107,fr91],[2,34621322,38081730,242497410,10007385860,31389208,3692930,57808885,182090315,69029343,63818651,132944990,8663660,90477091]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr107,fr92],[2,34621322,496132454,242455998,242497410,10007385860,31389208,3692930,251119658,63818651,502239216,238035642,251119658,463464248]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr107,fr108],[18,311591898,755988350,2182476690,90066472740,282502872,33236370,695196372,2260076922,574367859,1739367456,2472057520,174487806,329736742]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr90],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,1776861148,553944936,365459630,1024933114]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr108],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,1776861148,553944936,1390392744,1024933114]⟩,⟨[fr33,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr118],[2,34621322,367448360,242497410,10007385860,31389208,3692930,4970730,127406294,63818651,254812488,109351548,123713364,92324156]⟩,⟨[fr33,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr120],[6,103863966,825372612,727492230,30022157580,94167624,11078790,199560502,289894726,191455953,579789152,51082176,463464248,184648312]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr90,fr113],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,1776861148,553944936,1024933114,365459630]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr83,fr42,fr84,fr85,fr86,fr87,fr129,fr133],[6,103863966,727492230,30022157580,94167624,11078790,135217258,431642754,64343244,191455953,579789152,714106926,14912190,361908364]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr141,fr118],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,6724419874,773528824,711394699,452403440]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr118,fr141],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,6724419874,773528824,452403440,711394699]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr145],[54,934775694,2036232926,6547430070,270199418220,847508616,99709110,(-171732954),1390392744,1723103577,5218102368,7647904684,1220942350,271442064]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr39,fr83,fr42,fr85,fr86,fr87,fr25,fr146],[1,17310661,121248705,5003692930,15694604,9693767,85115154,68781051,216036920,77147871,156949586,33902667,7847302,90477091]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr8,fr42,fr86,fr87,fr76,fr147,fr141,fr131,fr148],[7,121174627,848740935,34783394512,109862228,12925255,(-111939370),261032906,833124747,62852246,62012379,121227999,446730557,176351100]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr26,fr39,fr42,fr84,fr85,fr86,fr87,fr27,fr148],[6,103863966,727492230,30022157580,94167624,169876591,195867571,(-169876591),184647113,191455953,398834970,518239355,180955381,271431273]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr141,fr161],[2,34621322,32668206,22731542,242497410,9944607444,31389208,3692930,3692930,18578307,132942592,238035642,31389208,90480688]⟩]
private theorem frk9:FQ.allOk 13 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr33,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr118,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1165324560,90480688,748675174]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr39,fr85,fr86,fr87,fr169,fr170,fr141,fr156],[10,173106610,1212487050,49534689984,156946040,545557616,319093255,1004478132,644620594,18464650,57244318,251119658,382216586]⟩,⟨[fr33,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr170,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1165324560,90480688,658194486]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr42,fr85,fr86,fr87,fr169,fr170,fr171],[2,34621322,32668206,242455998,242497410,10007385860,31389208,251119658,63818651,502239216,238035642,3692930,463464248,251119658]⟩,⟨[fr33,fr1,fr4,fr14,fr6,fr39,fr42,fr84,fr85,fr86,fr87,fr174,fr175,fr176],[1,17310661,121248705,5003692930,15694604,108042171,(-13233250),45854034,77147871,156949586,10975650,13233250,1846465,90477091]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr86,fr87,fr161,fr177],[3,51931983,118398857,190192627,363746115,15011078790,47083812,11732164,11732164,34698274,162257274,357053463,191455953,6192769]⟩,⟨[fr33,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr87,fr161,fr178],[1,17310661,55109171,24290329,121248705,5003692930,15694604,19387534,17598246,77550086,119017821,28622159,1846465]⟩,⟨[fr33,fr1,fr13,fr4,fr14,fr6,fr7,fr39,fr42,fr106,fr85,fr86,fr179,fr180],[6,103863966,361908364,727492230,30022157580,94167624,11078790,98004618,289894726,463464248,191455953,579789152,(-1237754684),289894726]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr65,fr66],[6,132624740,352239882,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-34624022),(-103863966)]⟩,⟨[fr33,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr181,fr182],[6,132624740,352239882,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-2700),34621322]⟩,⟨[fr33,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr38,fr83,fr42,fr106,fr183],[6,132624740,165464973,352239882,536036277,191455953,60138482784,30022157580,11078790,69239944,34620122,103860366,75130749,34624022]⟩,⟨[fr185,fr1,fr13,fr34,fr4,fr5,fr6,fr29,fr186,fr7,fr36,fr39,fr37],[2,34621322,87823197,5195281,61741179,63818651,20066009230,10007385860,19848302,3692930,100,52516508,59663705]⟩,⟨[fr185,fr2,fr89,fr3,fr5,fr6,fr29,fr7,fr38,fr36,fr39,fr41,fr42,fr43],[6,777367418,142179415,24004544,400684034,60138482784,30022157580,11078790,103863966,388223096,98004618,306513713,(-142179415),209228081]⟩,⟨[fr185,fr13,fr4,fr5,fr6,fr29,fr44,fr7,fr38,fr36,fr39,fr42,fr45,fr46],[2,212345888,94170672,31389158,20494859750,10007385860,149566274,3692930,34621322,333753970,32668206,(-149566274),306518458,32429493]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr38,fr36,fr42,fr47,fr48,fr12],[2,32668206,124283928,26418478,43959548,108018760,31389208,3692930,34621322,27235562,3692930,44200109,76629552,10007385860]⟩,⟨[fr185,fr1,fr2,fr5,fr6,fr29,fr7,fr36,fr40,fr42,fr47,fr48,fr133,fr58],[2,34621322,177120884,116896168,20046160928,10007385860,3692930,8663762,4331831,(-4331831),57409348,108232508,2556798,34443239]⟩,⟨[fr185,fr2,fr89,fr3,fr5,fr6,fr29,fr7,fr39,fr41,fr42,fr47,fr65,fr66],[6,777367418,142179415,24004544,400684034,60138482784,30022157580,11078790,98004618,306513713,(-142179415),209228081,(-388223096),(-103863966)]⟩,⟨[fr185,fr2,fr3,fr5,fr14,fr6,fr38,fr36,fr39,fr42,fr47,fr76,fr77,fr78],[12,1554734836,48009088,801368068,60044315160,188335248,207727932,776446192,196009236,(-284358830),111942449,284358830,22157580,613027426]⟩,⟨[fr185,fr22,fr13,fr4,fr14,fr6,fr38,fr36,fr47,fr77,fr79,fr80,fr87],[1,3053431,121227999,62779915,5003692930,15694604,17310661,17310711,30870589,1846465,19387534,125559829,153895556]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr42,fr47,fr81,fr25],[6,319352627,11862452,259750100,402620643,233808947,30022157580,94167624,51932133,103863966,51932133,42352994,221348009,40853343]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr47,fr81,fr27],[6,232799072,81105296,225128678,350688510,251119658,30022157580,94167624,103863966,103864266,59663705,134794454,11078790]⟩,⟨[fr185,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr36,fr42,fr47,fr82],[2,273850002,277543032,179677582,120589100,184648312,10007385860,31389208,3692930,34621322,333753770,(-149566174),120829661,153259104]⟩,⟨[fr185,fr1,fr28,fr4,fr6,fr8,fr39,fr83,fr42,fr84,fr85,fr86,fr87,fr12],[6,103863966,361908364,376679490,94167624,11078790,14912190,90480688,282520854,94167624,191455953,579789152,908461146,30022157580]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr88,fr12],[6,103863966,329736742,32171622,376679490,94167624,11078790,231732124,753358974,191455953,579789152,923373336,58162602,30022157580]⟩,⟨[fr185,fr1,fr89,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr90,fr91],[2,34621322,37355902,125559830,10007385860,31389208,3692930,80818666,228109877,63818651,132944990,307791112,23009781,90477091]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr88,fr90,fr92],[4,69242644,484911996,251119660,20014771720,62778416,7385860,254173089,127637302,508345978,615582224,6106862,248066227,182729815]⟩,⟨[fr185,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr42,fr106,fr85,fr86,fr107,fr12],[6,103863966,98004618,263903746,930483656,376679490,94167624,11078790,289894726,463464248,191455953,579789152,289894726,30022157580]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr7,fr83,fr42,fr106,fr85,fr86,fr87,fr107,fr91],[2,34621322,125559830,10007385860,31389208,3692930,57808885,182090315,69029343,63818651,132944990,31673740,8663660,90477091]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr107,fr92],[2,34621322,496132454,242455998,125559830,10007385860,31389208,3692930,251119658,63818651,502239216,307791112,251119658,463464248]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr107,fr108],[18,311591898,755988350,1130038470,90066472740,282502872,33236370,695196372,2260076922,574367859,1739367456,3099856750,174487806,329736742]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr90],[18,311591898,1451184722,1130038470,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,365459630,1024933114]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr108],[18,311591898,1451184722,1130038470,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1390392744,1024933114]⟩]
private theorem frk10:FQ.allOk 13 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr185,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr118],[2,34621322,367448360,125559830,10007385860,31389208,3692930,4970730,127406294,63818651,254812488,179107018,123713364,92324156]⟩,⟨[fr185,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr120],[6,103863966,825372612,376679490,30022157580,94167624,11078790,199560502,289894726,191455953,579789152,260348586,463464248,184648312]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr90,fr113],[18,311591898,1451184722,1130038470,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1024933114,365459630]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr83,fr42,fr84,fr85,fr86,fr87,fr129,fr133],[6,103863966,376679490,30022157580,94167624,11078790,135217258,431642754,64343244,191455953,579789152,923373336,14912190,361908364]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr141,fr118],[50,865533050,3138995750,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,711394699,452403440]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr118,fr141],[50,865533050,3138995750,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,452403440,711394699]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr145],[54,934775694,2036232926,3390115410,270199418220,847508616,99709110,(-171732954),1390392744,1723103577,5218102368,9531302374,1220942350,271442064]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr39,fr83,fr42,fr85,fr86,fr87,fr25,fr146],[1,17310661,62779915,5003692930,15694604,9693767,85115154,68781051,216036920,77147871,156949586,68780402,7847302,90477091]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr8,fr42,fr86,fr87,fr76,fr147,fr141,fr131,fr148],[7,121174627,439459405,34783394512,109862228,12925255,(-111939370),261032906,1077268892,62852246,62012379,121227999,446730557,176351100]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr26,fr39,fr42,fr84,fr85,fr86,fr87,fr27,fr148],[6,103863966,376679490,30022157580,94167624,169876591,195867571,(-169876591),184647113,191455953,398834970,727505765,180955381,271431273]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr141,fr161],[2,34621322,32668206,22731542,125559830,9944607444,31389208,3692930,3692930,18578307,132942592,307791112,31389208,90480688]⟩,⟨[fr185,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr118,fr133],[10,173106610,24853650,627799150,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,748675174]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr39,fr85,fr86,fr87,fr169,fr170,fr141,fr156],[10,173106610,627799150,49534689984,156946040,545557616,319093255,1004478132,993397944,18464650,57244318,251119658,382216586]⟩,⟨[fr185,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr170,fr133],[10,173106610,24853650,627799150,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,658194486]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr42,fr85,fr86,fr87,fr169,fr170,fr171],[2,34621322,32668206,242455998,125559830,10007385860,31389208,251119658,63818651,502239216,307791112,3692930,463464248,251119658]⟩,⟨[fr185,fr1,fr4,fr14,fr6,fr39,fr42,fr84,fr85,fr86,fr87,fr174,fr175,fr176],[1,17310661,62779915,5003692930,15694604,108042171,(-13233250),45854034,77147871,156949586,45853385,13233250,1846465,90477091]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr86,fr87,fr161,fr177],[3,51931983,118398857,190192627,188339745,15011078790,47083812,11732164,11732164,34698274,162257274,461686668,191455953,6192769]⟩,⟨[fr185,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr87,fr161,fr178],[1,17310661,55109171,24290329,62779915,5003692930,15694604,19387534,17598246,77550086,153895556,28622159,1846465]⟩,⟨[fr185,fr1,fr13,fr4,fr14,fr6,fr7,fr39,fr42,fr106,fr85,fr86,fr179,fr180],[6,103863966,361908364,376679490,30022157580,94167624,11078790,98004618,289894726,463464248,191455953,579789152,(-1028488274),289894726]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr65,fr66],[6,132624740,142973472,165464973,350688510,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-34624022),(-103863966)]⟩,⟨[fr185,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr181,fr182],[6,132624740,142973472,165464973,350688510,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-2700),34621322]⟩,⟨[fr185,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr38,fr83,fr42,fr106,fr183],[6,132624740,165464973,142973472,185223537,191455953,60138482784,30022157580,11078790,69239944,34620122,103860366,75130749,34624022]⟩,⟨[fr189,fr1,fr13,fr34,fr4,fr5,fr6,fr29,fr186,fr7,fr36,fr39,fr37],[2,34621322,87823197,5195281,178678759,63818651,20066009230,10007385860,19848302,3692930,100,52516508,59663705]⟩,⟨[fr189,fr22,fr2,fr5,fr6,fr29,fr7,fr38,fr36,fr39,fr40,fr41,fr42,fr43],[6,18444822,1491877998,320047546,60138482784,30022157580,11078790,103863966,511308950,320171782,203722342,614228348,(-203722342),332313935]⟩,⟨[fr189,fr13,fr4,fr5,fr6,fr29,fr44,fr7,fr38,fr36,fr39,fr42,fr45,fr46],[2,212345888,211108252,31389158,20494859750,10007385860,149566274,3692930,34621322,333753970,32668206,(-149566274),306518458,32429493]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr6,fr8,fr38,fr36,fr42,fr47,fr48,fr12],[2,32668206,124283928,26418478,160897128,108018760,31389208,3692930,34621322,27235562,3692930,44200109,76629552,10007385860]⟩,⟨[fr189,fr1,fr22,fr2,fr57,fr5,fr6,fr29,fr7,fr36,fr40,fr42,fr47,fr58],[2,34621322,1795738,190178492,4352536,4311124,20046160928,10007385860,3692930,238186386,119093143,(-119093143),59585616,153557087]⟩,⟨[fr189,fr22,fr2,fr5,fr6,fr29,fr7,fr39,fr40,fr41,fr42,fr47,fr65,fr66],[6,18444822,1491877998,320047546,60138482784,30022157580,11078790,320171782,203722342,614228348,(-203722342),332313935,(-511308950),(-103863966)]⟩,⟨[fr189,fr2,fr4,fr5,fr14,fr6,fr38,fr36,fr39,fr42,fr47,fr76,fr77,fr78],[4,550251004,209870616,275124204,20014771720,62778416,69242644,266816912,65336412,(-98787034),35313771,98787034,7385860,224346262]⟩,⟨[fr189,fr22,fr13,fr4,fr14,fr6,fr38,fr36,fr47,fr77,fr79,fr80,fr87],[1,3053431,121227999,121248705,5003692930,15694604,17310661,17310711,30870589,1846465,19387534,125559829,153895556]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr42,fr47,fr81,fr25],[6,319352627,11862452,259750100,753433383,233808947,30022157580,94167624,51932133,103863966,51932133,42352994,221348009,40853343]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr14,fr6,fr38,fr36,fr47,fr81,fr27],[6,232799072,81105296,225128678,701501250,251119658,30022157580,94167624,103863966,103864266,59663705,134794454,11078790]⟩]
private theorem frk11:FQ.allOk 13 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr189,fr22,fr2,fr3,fr4,fr5,fr14,fr6,fr8,fr38,fr36,fr42,fr47,fr82],[2,273850002,277543032,179677582,237526680,184648312,10007385860,31389208,3692930,34621322,333753770,(-149566174),120829661,153259104]⟩,⟨[fr189,fr1,fr28,fr4,fr6,fr8,fr39,fr83,fr42,fr84,fr85,fr86,fr87,fr12],[6,103863966,361908364,727492230,94167624,11078790,14912190,90480688,282520854,94167624,191455953,579789152,908461146,30022157580]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr88,fr12],[6,103863966,329736742,32171622,727492230,94167624,11078790,231732124,753358974,191455953,579789152,923373336,58162602,30022157580]⟩,⟨[fr189,fr1,fr89,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr90,fr91],[2,34621322,37355902,242497410,10007385860,31389208,3692930,80818666,228109877,63818651,132944990,307791112,23009781,90477091]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr88,fr90,fr92],[4,69242644,484911996,484994820,20014771720,62778416,7385860,254173089,127637302,508345978,615582224,6106862,248066227,182729815]⟩,⟨[fr189,fr1,fr28,fr13,fr2,fr4,fr6,fr7,fr42,fr106,fr85,fr86,fr107,fr12],[6,103863966,98004618,263903746,930483656,727492230,94167624,11078790,289894726,463464248,191455953,579789152,289894726,30022157580]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr7,fr83,fr42,fr106,fr85,fr86,fr87,fr107,fr91],[2,34621322,242497410,10007385860,31389208,3692930,57808885,182090315,69029343,63818651,132944990,31673740,8663660,90477091]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr7,fr42,fr85,fr86,fr87,fr107,fr92],[2,34621322,496132454,242455998,242497410,10007385860,31389208,3692930,251119658,63818651,502239216,307791112,251119658,463464248]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr7,fr83,fr42,fr85,fr86,fr87,fr107,fr108],[18,311591898,755988350,2182476690,90066472740,282502872,33236370,695196372,2260076922,574367859,1739367456,3099856750,174487806,329736742]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr90],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,365459630,1024933114]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr113,fr108],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1390392744,1024933114]⟩,⟨[fr189,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr118],[2,34621322,367448360,242497410,10007385860,31389208,3692930,4970730,127406294,63818651,254812488,179107018,123713364,92324156]⟩,⟨[fr189,fr1,fr28,fr4,fr14,fr6,fr8,fr39,fr42,fr85,fr86,fr87,fr113,fr120],[6,103863966,825372612,727492230,30022157580,94167624,11078790,199560502,289894726,191455953,579789152,260348586,463464248,184648312]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr76,fr90,fr113],[18,311591898,1451184722,2182476690,90066472740,282502872,33236370,869684178,574367859,1739367456,2404660378,553944936,1024933114,365459630]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr83,fr42,fr84,fr85,fr86,fr87,fr129,fr133],[6,103863966,727492230,30022157580,94167624,11078790,135217258,431642754,64343244,191455953,579789152,923373336,14912190,361908364]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr141,fr118],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,711394699,452403440]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr118,fr141],[50,865533050,6062435250,248761857102,784730200,92323250,92323250,525738941,1595466275,5133178560,8468306624,773528824,452403440,711394699]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr108,fr145],[54,934775694,2036232926,6547430070,270199418220,847508616,99709110,(-171732954),1390392744,1723103577,5218102368,9531302374,1220942350,271442064]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr39,fr83,fr42,fr85,fr86,fr87,fr25,fr146],[1,17310661,121248705,5003692930,15694604,9693767,85115154,68781051,216036920,77147871,156949586,68780402,7847302,90477091]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr8,fr42,fr86,fr87,fr76,fr147,fr141,fr131,fr148],[7,121174627,848740935,34783394512,109862228,12925255,(-111939370),261032906,1077268892,62852246,62012379,121227999,446730557,176351100]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr26,fr39,fr42,fr84,fr85,fr86,fr87,fr27,fr148],[6,103863966,727492230,30022157580,94167624,169876591,195867571,(-169876591),184647113,191455953,398834970,727505765,180955381,271431273]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr85,fr86,fr87,fr141,fr161],[2,34621322,32668206,22731542,242497410,9944607444,31389208,3692930,3692930,18578307,132942592,307791112,31389208,90480688]⟩,⟨[fr189,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr118,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,748675174]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr39,fr85,fr86,fr87,fr169,fr170,fr141,fr156],[10,173106610,1212487050,49534689984,156946040,545557616,319093255,1004478132,993397944,18464650,57244318,251119658,382216586]⟩,⟨[fr189,fr1,fr57,fr4,fr14,fr6,fr8,fr42,fr84,fr85,fr86,fr87,fr170,fr133],[10,173106610,24853650,1212487050,50036929300,156946040,18464650,18464650,247426728,319093255,1026635712,1514101910,90480688,658194486]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr42,fr85,fr86,fr87,fr169,fr170,fr171],[2,34621322,32668206,242455998,242497410,10007385860,31389208,251119658,63818651,502239216,307791112,3692930,463464248,251119658]⟩,⟨[fr189,fr1,fr4,fr14,fr6,fr39,fr42,fr84,fr85,fr86,fr87,fr174,fr175,fr176],[1,17310661,121248705,5003692930,15694604,108042171,(-13233250),45854034,77147871,156949586,45853385,13233250,1846465,90477091]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr8,fr42,fr84,fr86,fr87,fr161,fr177],[3,51931983,118398857,190192627,363746115,15011078790,47083812,11732164,11732164,34698274,162257274,461686668,191455953,6192769]⟩,⟨[fr189,fr1,fr28,fr13,fr4,fr14,fr6,fr84,fr85,fr86,fr87,fr161,fr178],[1,17310661,55109171,24290329,121248705,5003692930,15694604,19387534,17598246,77550086,153895556,28622159,1846465]⟩,⟨[fr189,fr1,fr13,fr4,fr14,fr6,fr7,fr39,fr42,fr106,fr85,fr86,fr179,fr180],[6,103863966,361908364,727492230,30022157580,94167624,11078790,98004618,289894726,463464248,191455953,579789152,(-1028488274),289894726]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr65,fr66],[6,132624740,142973472,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-34624022),(-103863966)]⟩,⟨[fr189,fr28,fr2,fr3,fr4,fr5,fr6,fr29,fr7,fr83,fr42,fr106,fr181,fr182],[6,132624740,142973472,165464973,701501250,191455953,60138482784,30022157580,11078790,34620122,103860366,75130749,(-2700),34621322]⟩]
private theorem frk12:FQ.allOk 13 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr189,fr28,fr13,fr2,fr4,fr5,fr6,fr29,fr7,fr38,fr83,fr42,fr106,fr183],[6,132624740,165464973,142973472,536036277,191455953,60138482784,30022157580,11078790,69239944,34620122,103860366,75130749,34624022]⟩]
private theorem frk13:FQ.allOk 13 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr33,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr42,fr86,fr87,fr128,fr129,fr130,fr131],[1,17310661,177701890,121248705,5003692930,15694604,1846465,36565967,177042158,207820398,234318801,5765049,123148282,11530098,294420611]⟩,⟨[fr185,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr42,fr86,fr87,fr128,fr129,fr130,fr131],[1,17310661,177701890,62779915,5003692930,15694604,1846465,36565967,177042158,207820398,269196536,5765049,123148282,11530098,294420611]⟩,⟨[fr189,fr1,fr22,fr4,fr14,fr6,fr8,fr83,fr42,fr86,fr87,fr128,fr129,fr130,fr131],[1,17310661,177701890,121248705,5003692930,15694604,1846465,36565967,177042158,207820398,269196536,5765049,123148282,11530098,294420611]⟩]
private theorem frk14:FQ.allOk 14 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE32den0x66:EvenRules53 32 ⟨242476704,121227999,-119017821,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 0 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 2 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 3 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 4 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 6 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.q.hs h.bi h.so un ut yn hg hw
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 1 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 2 ζ h.q.he.1 h.q.hi h.bi un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 3 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 4 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 5 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 6 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 7 ζ h.b0 h.bi h.so h.pay.pole.1 un cm hg high.eq d0x0 d2x1 d3x0 d4x0 d5x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 8 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 9 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 11 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 12 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 13 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 16 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 19 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 20 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 21 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 22 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 0 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 24 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 25 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 25 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 28 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 29 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 30 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 28 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 29 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 30 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk9 31 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 0 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 1 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 2 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 3 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 4 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 5 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 7 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 8 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 9 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 10 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
theorem peakE32den1x66:EvenRules53 32 ⟨184007914,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 8 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 9 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 10 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 12 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya d0x0 d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 14 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 15 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 11 ζ h.q.hc h.q.hi h.q.hr h.bi h.so un ut ue yn hg ie hw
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 12 ζ h.q.hv.1 h.q.ha h.b0 h.so un ut yn cm hg ie hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 13 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 14 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 15 ζ h.q.hc h.q.hv.1 h.so un ut yn hg la high.eq d0x0 d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 16 ζ h.q.hv.1 h.q.ha h.b0 h.so un ut yn ie hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 17 ζ h.q.hv.1 h.b0 h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 18 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 21 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 22 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 24 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 27 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 30 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk10 31 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 0 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 1 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 2 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 1 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 3 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 5 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 6 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 7 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 8 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 10 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 12 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 13 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 15 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 19 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 20 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 21 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
theorem peakE32den2x66:EvenRules53 32 ⟨242476704,121227999,-153895556,63818651,42353644,-74781788,-61741178,1846465,17310661,91115891,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 16 ζ h.q.hc h.q.hv.1 h.b0 h.bi h.so un yn ay erz az d0x0 d1x0
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn ezr kwz d0x0 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 18 ζ h.q.hc h.q.hv.1 h.so h.pay.pole.1 un ay ez erz d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 19 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay erz d1x1 d3x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 20 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 un ay erz az d0x0 d1x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 21 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ya erz d1x1 d2x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 22 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 frk8 23 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut yn kz d0x0
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 22 ζ h.q.hc h.q.hi h.q.hr h.bi h.so un ut ue yn hg ie hw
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 23 ζ h.q.he.2 h.q.hv.1 h.so un ut yn cm hg ie la hw high.eq d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 24 ζ h.q.hi h.bi h.so un ut av yn cm hg ie high.eq d1x0 d2x0
   ·rcases h.highCash64 high.toHigh53 with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 25 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ay cm hg high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases step53 e (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.b0 h.so ie high.eq d0x0 d1x0 d2x0 d3x0 d4x0
      ·rcases splitGap53 h.q.hp (by decide) (12) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 26 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut yn hg la high.eq d0x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 high.eq d1x0 d2x0 d3x0 d4x0 d5x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 27 ζ h.q.he.2 h.q.hv.1 h.so un ut yn ie la hw high.eq d0x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 ay d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (13) with d4x0|d4x0
      ·rcases step53 k (19) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 28 ζ h.q.hv.1 h.bi h.so h.pay.pole.1 un cm hg ie high.eq d0x0 d2x1 d3x0 d5x0
       ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 29 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 un cm hg d0x0 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 3 d2x1 d6x1
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 30 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm high.eq d0x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk11 31 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un cm hg d0x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 0 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so h.pay.pole.1 un ay cm hg high.eq d0x0 d2x2
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.highCash64 high.toHigh53 with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 1 ζ h.q.hc h.q.he.1 h.bi un ay ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.bi un yn lm high.eq d0x0 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 3 ζ h.q.hc h.q.ha h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d3x0 d5x1 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d2x0 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.hi high.eq d1x0 d2x0 d3x0 d5x1 d5x2 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.hv.1 ie lm high.eq d3x0 d5x1
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi un yn high.eq high.w2 d0x0 d1x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (10) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 6 ζ h.q.hc h.bi h.pay.pole.1 un yn lm high.eq high.w2 d0x0 d1x0 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 7 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un yn high.eq d0x0 d1x0 d2x0 d4x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 8 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn lm high.eq d0x0 d1x0 d2x0 d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.hv.1 ie lm high.eq d4x0 d5x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x0 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 9 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 10 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d5x1
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 hg ie high.eq d3x1 d3x2 d5x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 11 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 12 ζ h.q.hc h.q.he.1 h.bi h.pay.pole.1 un ay ie high.eq d0x0 d1x0 d2x0 d3x2 d4x0
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x1 d4x1 d4x2
      ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 a (3) with d6x0|d6x0
        ·rcases step53 p (53) with d7x0|d7x0
         ·rcases step53 k (26) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14 2 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ay lm high.eq d1x0 d2x0 d3x3 d6x0 d7x0 d8x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d2x0 d4x1 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ay lm high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 ay d6x0 d7x0
         ·rcases step53 r (23) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 hg lm d2x0 d4x1 d6x0 d8x0
          ·rcases step53 p (35) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (11) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d5x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 ay d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (11) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 hg lm d2x0 d4x1 d5x0 d7x0
         ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d8x0|d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hi high.eq d1x0 d2x0 d3x2 d4x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d4x1 d8x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases step53 k (26) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 18 ζ h.q.hc h.bi h.pay.pole.1 un ay ie lm high.eq d0x0 d1x0 d2x0 d5x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (11) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 19 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d1x0 d2x0 d3x1 d4x1 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.1 ay high.eq d1x0 d4x1 d5x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 ay d5x0 d6x0
       ·rcases splitGap53 h.q.hp (by decide) (11) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d5x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·rcases step53 k (27) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 ie d0x0 d1x0 d3x0 d6x0 d7x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d7x0 d9x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d6x0 d8x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 h.q.he.1 high.eq d1x0 d4x1 d6x0 d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d7x0 d8x0
          ·rcases step53 r (25) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d7x0 d9x0
           ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d10x0|d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 23 ζ h.q.hc h.bi h.pay.pole.1 un ie d0x0 d1x0 d2x0 d8x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 24 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d10x0 d11x0
             ·rcases step53 k (27) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ie high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 27 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 29 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ie high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 30 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk12 31 ζ h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut yn lm high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so un ut yn cm lm high.eq high.w2 d1x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE32Cert0x66

section ProofsBranchE64Cert0x66
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 167421866 (.sub (.v 0) (.v 1))) (.mul 83703824 (.v 1))) (.mul (-82177633) (.v 2))) (.mul 44207726 (.v 3))) (.mul 32196067 (.sub (.v 4) (.v 5)))) (.mul (-10743134) (.v 6))) (.mul (-43795930) (.sub (.v 7) (.v 5)))) (.mul (-1820428) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11188665 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr6:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr7:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr8:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr9:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr10:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr12:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 167421866 (.sub (.v 0) (.v 1))) (.mul 83703824 (.v 1))) (.mul (-82177633) (.v 2))) (.mul 44207726 (.v 3))) (.mul 32196067 (.sub (.v 4) (.v 5)))) (.mul (-10743134) (.v 6))) (.mul (-43795930) (.sub (.v 7) (.v 5)))) (.mul (-1820428) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 11188665 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr14:FQ.R:=.le (.k 64) (.v 12)
private noncomputable def Bfr15:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr16:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr17:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr18:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr19:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr20:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr21:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def Bfr22:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr23:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def Bfr24:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def Bfr25:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr26:FQ.R:=.le (.sub (.v 12) (.k 64)) (.v 11)
private noncomputable def Bfr27:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def Bfr28:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 12)) (.v 8)) (.v 4))
private noncomputable def Bfr29:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 2))
private noncomputable def Bfr30:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def Bfr31:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 25))
private noncomputable def Bfr32:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr33:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def Bfr34:FQ.R:=.le (.mul 2 (.add (.k 25) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr35:FQ.R:=.eq (.v 12) (.k 64)
private noncomputable def Bfr36:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr37:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr38:FQ.R:=.eq (.v 12) (.mul 2 (.k 64))
private noncomputable def Bfr39:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def Bfr40:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr41:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr42:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr43:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 64 (.k 2))
private noncomputable def Bfr44:FQ.R:=.eq (.v 7) (.mul 3 (.k 64))
private noncomputable def Bfr45:FQ.R:=.le (.mul 4 (.k 64)) (.v 7)
private noncomputable def Bfr46:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr47:FQ.R:=.le (.v 4) (.k 52)
private noncomputable def Bfr48:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 4)
private noncomputable def Bfr49:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def Bfr50:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr51:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 12)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def Bfr52:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr53:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr54:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr55:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr56:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def Bfr57:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def Bfr58:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr59:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def Bfr60:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr61:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr62:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr63:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def Bfr64:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def Bfr65:FQ.R:=.le (.mul 64 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr66:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr67:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr68:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr69:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr70:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr71:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def Bfr72:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 0) (.v 1)) (.v 0)
private noncomputable def Bfr74:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def Bfr75:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr76:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def Bfr77:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.add (.mul 4 (.v 12)) (.mul 4 (.v 4))) (.mul 7 (.v 0))) (.mul 2 (.v 10)))
private noncomputable def Bfr78:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def Bfr79:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def Bfr80:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def Bfr81:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def Bfr82:FQ.R:=.le (.v 8) (.k 146)
private noncomputable def Bfr83:FQ.R:=.le (.v 5) (.k 87)
private noncomputable def Bfr84:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr85:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr86:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def Bfr87:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr88:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 4)
private noncomputable def Bfr89:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 22))
private noncomputable def Bfr90:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr91:FQ.R:=.le (.v 8) (.k 7)
private noncomputable def Bfr92:FQ.R:=.le (.add (.k 7) (.k 1)) (.v 8)
private noncomputable def Bfr93:FQ.R:=.le (.v 3) (.k 54)
private noncomputable def Bfr94:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 3)
private noncomputable def Bfr95:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr96:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def Bfr97:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr98:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def Bfr99:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 13))
private noncomputable def Bfr100:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr101:FQ.R:=.le (.v 13) (.k 156)
private noncomputable def Bfr102:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def Bfr103:FQ.R:=.le (.v 7) (.k 87)
private noncomputable def Bfr104:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 4))
private noncomputable def Bfr105:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def Bfr106:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def Bfr107:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr108:FQ.R:=.le (.mul 2 (.add (.k 4) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr109:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 23))
private noncomputable def Bfr110:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr111:FQ.R:=.le (.v 7) (.k 90)
private noncomputable def Bfr112:FQ.R:=.le (.add (.k 90) (.k 1)) (.v 5)
private noncomputable def Bfr113:FQ.R:=.le (.v 2) (.k 54)
private noncomputable def Bfr114:FQ.R:=.le (.v 8) (.mul 4 (.k 0))
private noncomputable def Bfr115:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 0)
private noncomputable def Bfr116:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 8)
private noncomputable def Bfr117:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr118:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 6)
private noncomputable def Bfr119:FQ.R:=.le (.v 13) (.k 122)
private noncomputable def Bfr120:FQ.R:=.le (.v 8) (.k 8)
private noncomputable def Bfr121:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def Bfr122:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def Bfr123:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr124:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 5)
private noncomputable def Bfr125:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def Bfr126:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def Bfr127:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def Bfr128:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr129:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 4))
private noncomputable def Bfr130:FQ.R:=.le (.v 9) (.k 122)
private noncomputable def Bfr131:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr132:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr133:FQ.R:=.le (.v 9) (.k 126)
private noncomputable def Bfr134:FQ.R:=.le (.add (.k 54) (.k 1)) (.v 2)
private noncomputable def Bfr135:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr136:FQ.R:=.le (.v 8) (.mul 4 (.k 1))
private noncomputable def Bfr137:FQ.R:=.le (.v 13) (.k 158)
private noncomputable def Bfr138:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr139:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr140:FQ.R:=.le (.add (.mul 4 (.k 0)) (.k 4)) (.v 4)
private noncomputable def Bfr141:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def Bfr142:FQ.R:=.le (.v 13) (.k 119)
private noncomputable def Bfr143:FQ.R:=.le (.v 4) (.k 47)
private noncomputable def Bfr144:FQ.R:=.le (.v 9) (.k 119)
private noncomputable def Bfr145:FQ.R:=.le (.add (.k 47) (.k 1)) (.v 3)
private noncomputable def Bfr146:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr147:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 8)
private noncomputable def Bfr148:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr149:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr150:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def Bfr151:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 7 (.v 0))) (.mul 2 (.v 6)))
private noncomputable def Bfr152:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr153:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr154:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr155:FQ.R:=.le (.v 0) (.k 44)
private noncomputable def Bfr156:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr157:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def Bfr158:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def Bfr159:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr160:FQ.R:=.le (.v 5) (.mul 4 (.k 0))
private noncomputable def Bfr161:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def Bfr162:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 2))
private noncomputable def Bfr163:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr164:FQ.R:=.le (.v 4) (.k 46)
private noncomputable def Bfr165:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr166:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr167:FQ.R:=.le (.add (.k 46) (.k 1)) (.v 4)
private noncomputable def Bfr168:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 5))
private noncomputable def Bfr169:FQ.R:=.le (.v 4) (.k 48)
private noncomputable def Bfr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 24))
private noncomputable def Bfr171:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 4)
private noncomputable def Bfr172:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr173:FQ.R:=.le (.mul 2 (.add (.k 24) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr174:FQ.R:=.le (.v 4) (.k 50)
private noncomputable def Bfr175:FQ.R:=.le (.add (.k 50) (.k 1)) (.v 4)
private noncomputable def Bfr176:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def Bfr177:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def Bfr178:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.k 1)) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr179:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr180:FQ.R:=.le (.v 3) (.mul 4 (.k 1))
private noncomputable def Bfr181:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 35 (.v 4))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def Bfr182:FQ.R:=.le (.add (.mul 4 (.k 1)) (.k 4)) (.v 6)
private noncomputable def Bfr183:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 23))
private noncomputable def Bfr184:FQ.R:=.le (.v 8) (.k 374)
private noncomputable def Bfr185:FQ.R:=.le (.v 5) (.k 89)
private noncomputable def Bfr186:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def Bfr187:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 23))
private noncomputable def Bfr188:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 3)
private noncomputable def Bfr189:FQ.R:=.le (.mul 2 (.add (.k 23) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def Bfr190:FQ.R:=.le (.v 3) (.mul 4 (.k 2))
private noncomputable def Bfr191:FQ.R:=.le (.add (.mul 4 (.k 2)) (.k 4)) (.v 8)
private noncomputable def Bfr192:FQ.R:=.le (.v 8) (.mul 4 (.k 3))
private noncomputable def Bfr193:FQ.R:=.le (.add (.mul 4 (.k 3)) (.k 4)) (.v 8)
private noncomputable def Bfr194:FQ.R:=.le (.v 8) (.mul 4 (.k 4))
private noncomputable def Bfr195:FQ.R:=.le (.add (.mul 4 (.k 4)) (.k 4)) (.v 5)
private noncomputable def Bfr196:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 13)
private noncomputable def Bfr197:FQ.R:=.le (.v 13) (.k 390)
private noncomputable def Bfr198:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 4)
private noncomputable def Bfr199:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 10))
private noncomputable def Bfr200:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def Bfr201:FQ.R:=.le (.v 8) (.k 390)
private noncomputable def Bfr202:FQ.R:=.le (.v 6) (.mul 4 (.k 5))
private noncomputable def Bfr203:FQ.R:=.le (.add (.mul 4 (.k 5)) (.k 4)) (.v 8)
private noncomputable def Bfr204:FQ.R:=.le (.v 3) (.k 55)
private noncomputable def Bfr205:FQ.R:=.le (.add (.k 55) (.k 1)) (.v 3)
private noncomputable def Bfr206:FQ.R:=.le (.v 8) (.mul 4 (.k 5))
private noncomputable def Bfr207:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr208:FQ.R:=.eq (.v 12) (.mul 3 (.k 64))
private noncomputable def Bfr209:FQ.R:=.le (.mul 2 (.v 12)) (.mul 3 (.v 11))
private noncomputable def Bfr210:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def Bfr211:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 162612507 (.sub (.v 0) (.v 1))) (.mul 76298920 (.v 1))) (.mul (-84725426) (.v 2))) (.mul 39501868 (.v 3))) (.mul 28960655 (.sub (.v 4) (.v 5)))) (.mul (-9697482) (.v 6))) (.mul (-39264488) (.sub (.v 7) (.v 5)))) (.mul (-1566833) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 10067052 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr212:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr213:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 162612507 (.sub (.v 0) (.v 1))) (.mul 76298920 (.v 1))) (.mul (-84725426) (.v 2))) (.mul 39501868 (.v 3))) (.mul 28960655 (.sub (.v 4) (.v 5)))) (.mul (-9697482) (.v 6))) (.mul (-39264488) (.sub (.v 7) (.v 5)))) (.mul (-1566833) (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 10067052 (.v 11))) (.mul 50 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 50 (.v 12))) (.k 0)
private noncomputable def Bfr214:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr215:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def Bfr216:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def Bfr217:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def Bfr218:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def Bfr219:FQ.R:=.le (.v 8) (.k 156)
private noncomputable def Bfr220:FQ.R:=.le (.v 6) (.k 4)
private noncomputable def Bfr221:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 5)
private noncomputable def Bfr222:FQ.R:=.le (.v 8) (.k 4)
private noncomputable def Bfr223:FQ.R:=.le (.v 5) (.k 4)
private noncomputable def Bfr224:FQ.R:=.le (.v 13) (.k 126)
private noncomputable def Bfr225:FQ.R:=.le (.v 6) (.mul 4 (.k 1))
private noncomputable def Bfr226:FQ.R:=.le (.v 8) (.k 158)
private noncomputable def Bfr227:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35060363 (.sub (.v 0) (.v 1))) (.mul 2529007 (.v 1))) (.mul (-30540468) (.v 2))) (.mul 8704920 (.v 3))) (.mul 6565914 (.sub (.v 4) (.v 5)))) (.mul (-15270234) (.v 6))) (.mul (-8671810) (.sub (.v 7) (.v 5)))) (.mul 1053123 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2033175 (.v 11))) (.mul 5000000000 (.v 10))) (.k 0)
private noncomputable def Bfr228:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def Bfr229:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr230:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr231:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def Bfr232:FQ.R:=.le (.v 3) (.neg (.k 1))
private noncomputable def Bfr233:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr234:FQ.R:=.le (.add (.neg (.k 1)) (.k 1)) (.v 3)
private noncomputable def Bfr235:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr236:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr237:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr238:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr239:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr240:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def Bfr241:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr242:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def Bfr243:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def Bfr244:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def Bfr245:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def Bfr246:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def Bfr247:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr248:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr249:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr250:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr251:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr252:FQ.R:=.le (.k 64) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr253:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr254:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 35060363 (.sub (.v 0) (.v 1))) (.mul 2529007 (.v 1))) (.mul (-30540468) (.v 2))) (.mul 8704920 (.v 3))) (.mul 6565914 (.sub (.v 4) (.v 5)))) (.mul (-15270234) (.v 6))) (.mul (-8671810) (.sub (.v 7) (.v 5)))) (.mul 1053123 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 2033175 (.v 11))) (.mul 13132240 (.v 6))) (.mul 5000000000 (.v 10))) (.mul 26858 (.v 12))) (.k 0)
private noncomputable def Bfr256:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr257:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.neg (.k 1)))
private noncomputable def Bfr258:FQ.R:=.le (.sub (.sub (.mul 2 (.v 5)) (.v 3)) (.mul 6 (.v 0))) (.mul 4 (.v 2))
private noncomputable def Bfr259:FQ.R:=.le (.v 4) (.v 3)
private noncomputable def Bfr260:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr261:FQ.R:=.le (.v 2) (.neg (.k 1))
private noncomputable def Bfr262:FQ.R:=.le (.mul 64 (.add (.neg (.k 1)) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def Bfr263:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr264:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def Bfr265:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr266:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 0))
private noncomputable def Bfr267:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 6)
private noncomputable def Bfr268:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 0))
private noncomputable def Bfr269:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 0))
private noncomputable def Bfr270:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def Bfr271:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def Bfr272:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def Bfr273:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr274:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 3)
private noncomputable def Bfr275:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr276:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 0))
private noncomputable def Bfr277:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr278:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr279:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr280:FQ.R:=.le (.mul 64 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr281:FQ.R:=.le (.v 2) (.k 3)
private noncomputable def Bfr282:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def Bfr283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def Bfr284:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr285:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def Bfr286:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def Bfr287:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def Bfr288:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr289:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def Bfr290:FQ.R:=.le (.v 7) (.k 77)
private noncomputable def Bfr291:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 64 (.k 2))
private noncomputable def Bfr292:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 6)
private noncomputable def Bfr293:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 25))
private noncomputable def Bfr294:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def Bfr295:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr296:FQ.R:=.eq (.v 5) (.mul 3 (.k 64))
private noncomputable def Bfr297:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 63))
private noncomputable def Bfr298:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr299:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def Bfr300:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 64 (.k 7))
private noncomputable def Bfr301:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def Bfr302:FQ.R:=.le (.mul 64 (.add (.k 7) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr303:FQ.R:=.le (.v 3) (.k 127)
private noncomputable def Bfr304:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 3)
private noncomputable def Bfr305:FQ.R:=.le (.k 64) (.v 8)
private noncomputable def Bfr306:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr307:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 6)) (.k 1)) (.v 5)) (.v 7)) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr308:FQ.R:=.le (.v 6) (.k 85)
private noncomputable def Bfr309:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def Bfr310:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def Bfr311:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr312:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def Bfr313:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr314:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr315:FQ.R:=.le (.v 3) (.k 43)
private noncomputable def Bfr316:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr317:FQ.R:=.le (.v 2) (.k 43)
private noncomputable def Bfr318:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def Bfr319:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 6)
private noncomputable def Bfr320:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 3)
private noncomputable def Bfr321:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def Bfr322:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 3)
private noncomputable def Bfr323:FQ.R:=.le (.add (.k 43) (.k 1)) (.v 0)
private noncomputable def Bfr324:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def Bfr325:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 64 (.k 2))
private noncomputable def Bfr326:FQ.R:=.le (.v 5) (.add (.k 1) (.sub (.v 5) (.v 6)))
private noncomputable def Bfr327:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def Bfr328:FQ.R:=.le (.sub (.v 5) (.v 6)) (.mul 2 (.k 0))
private noncomputable def Bfr329:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def Bfr330:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr331:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def Bfr332:FQ.R:=.le (.v 8) (.k 375)
private noncomputable def Bfr333:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 2)
private noncomputable def Bfr334:FQ.R:=.le (.v 5) (.k 88)
private noncomputable def Bfr335:FQ.R:=.le (.v 13) (.k 377)
private noncomputable def Bfr336:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr337:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5))) (.mul 35 (.v 5))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr338:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def Bfr339:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def Bfr340:FQ.R:=.le (.v 9) (.k 377)
private noncomputable def Bfr341:FQ.R:=.le (.v 7) (.k 88)
private noncomputable def Bfr342:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 7)
private noncomputable def Bfr343:FQ.R:=.le (.v 7) (.k 257)
private noncomputable def Bfr344:FQ.R:=.eq (.v 6) (.mul 3 (.k 64))
private noncomputable def Bfr345:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def Bfr346:FQ.R:=.le (.v 2) (.k 129)
private noncomputable def Bfr347:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr348:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def Bfr349:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def Bfr350:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr351:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr352:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr353:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 64))
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr60,Bfr61],[1,1]⟩,⟨[Bfr115,Bfr74],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr73,Bfr74,Bfr75],[1,1,1]⟩,⟨[Bfr155,Bfr96,Bfr156],[1,1,1]⟩,⟨[Bfr73,Bfr217,Bfr75],[1,1,1]⟩,⟨[Bfr236,Bfr67,Bfr237],[1,1,1]⟩,⟨[Bfr313,Bfr61,Bfr237],[1,1,1]⟩,⟨[Bfr347,Bfr348,Bfr349],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr3,Bfr67,Bfr135,Bfr19],[2,1,1,3]⟩]
private theorem Bfrk2:FQ.allOk 3 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr84,Bfr6,Bfr19,Bfr95,Bfr96],[3,2,1,1,2]⟩,⟨[Bfr241,Bfr275,Bfr276,Bfr234,Bfr245],[2,1,1,3,2]⟩,⟨[Bfr241,Bfr322,Bfr323,Bfr324,Bfr325],[2,2,2,2,1]⟩]
private theorem Bfrk3:FQ.allOk 4 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr32,Bfr176,Bfr177,Bfr178,Bfr179,Bfr180],[4,1,2,1,3,2]⟩,⟨[Bfr32,Bfr176,Bfr177,Bfr178,Bfr189,Bfr190],[4,1,2,1,3,2]⟩,⟨[Bfr241,Bfr242,Bfr243,Bfr244,Bfr245],[1,2,2,1,1]⟩,⟨[Bfr32,Bfr152,Bfr270,Bfr271,Bfr272],[2,2,2,2,1]⟩,⟨[Bfr152,Bfr270,Bfr271,Bfr277,Bfr272],[2,2,2,(-2),1]⟩,⟨[Bfr152,Bfr270,Bfr281,Bfr277,Bfr272],[2,2,2,(-2),1]⟩]
private theorem Bfrk4:FQ.allOk 5 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr84,Bfr85,Bfr86,Bfr67,Bfr87,Bfr88,Bfr89],[19,2,8,5,5,10,8]⟩,⟨[Bfr84,Bfr85,Bfr86,Bfr67,Bfr87,Bfr89,Bfr88],[19,2,8,5,5,8,10]⟩,⟨[Bfr84,Bfr138,Bfr139,Bfr67,Bfr87,Bfr140,Bfr141],[7,8,2,3,3,6,12]⟩,⟨[Bfr32,Bfr152,Bfr138,Bfr148,Bfr139,Bfr141,Bfr140],[3,2,4,1,1,6,3]⟩,⟨[Bfr84,Bfr32,Bfr152,Bfr85,Bfr86,Bfr109,Bfr186],[2,5,5,1,4,4,5]⟩,⟨[Bfr32,Bfr258,Bfr259,Bfr165,Bfr260,Bfr261,Bfr262],[12,2,12,12,10,22,7]⟩,⟨[Bfr84,Bfr32,Bfr152,Bfr5,Bfr138,Bfr139,Bfr294],[5,3,3,3,4,1,6]⟩,⟨[Bfr84,Bfr32,Bfr152,Bfr5,Bfr139,Bfr296,Bfr297],[5,3,3,3,1,(-4),6]⟩,⟨[Bfr84,Bfr138,Bfr139,Bfr67,Bfr87,Bfr250,Bfr154],[19,8,2,3,3,6,12]⟩]
private theorem Bfrk5:FQ.allOk 6 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr62,Bfr97,Bfr65,Bfr98,Bfr67,Bfr68,Bfr81,Bfr69],[11,2,5,8,5,5,2,10]⟩,⟨[Bfr62,Bfr97,Bfr65,Bfr98,Bfr67,Bfr68,Bfr112,Bfr113],[11,2,4,8,5,5,2,8]⟩,⟨[Bfr84,Bfr121,Bfr122,Bfr123,Bfr67,Bfr87,Bfr124,Bfr109],[29,12,(-10),2,5,5,10,18]⟩,⟨[Bfr32,Bfr152,Bfr121,Bfr148,Bfr153,Bfr122,Bfr150,Bfr154],[6,4,2,2,2,3,3,3]⟩,⟨[Bfr32,Bfr152,Bfr157,Bfr121,Bfr148,Bfr158,Bfr141,Bfr159],[3,2,3,4,1,1,6,3]⟩,⟨[Bfr32,Bfr148,Bfr153,Bfr122,Bfr150,Bfr160],[3,3,1,2,2,1]⟩,⟨[Bfr32,Bfr152,Bfr165,Bfr97,Bfr65,Bfr98,Bfr166,Bfr69],[10,4,6,2,5,8,2,10]⟩,⟨[Bfr32,Bfr152,Bfr165,Bfr97,Bfr65,Bfr98,Bfr188,Bfr69],[10,6,4,2,5,8,2,10]⟩,⟨[Bfr32,Bfr152,Bfr165,Bfr97,Bfr65,Bfr98,Bfr131,Bfr69],[10,4,6,2,5,8,2,10]⟩,⟨[Bfr32,Bfr152,Bfr121,Bfr148,Bfr122,Bfr123,Bfr195,Bfr69],[5,3,6,2,(-5),1,5,9]⟩,⟨[Bfr84,Bfr121,Bfr122,Bfr123,Bfr67,Bfr87,Bfr89,Bfr221],[29,12,(-10),2,5,5,18,10]⟩,⟨[Bfr84,Bfr122,Bfr123,Bfr98,Bfr67,Bfr87,Bfr223,Bfr88],[11,8,2,24,5,5,8,18]⟩,⟨[Bfr62,Bfr97,Bfr65,Bfr98,Bfr67,Bfr68,Bfr131,Bfr113],[9,2,5,8,5,5,2,10]⟩,⟨[Bfr260,Bfr4,Bfr25,Bfr32,Bfr265,Bfr266,Bfr267,Bfr268],[2,7,3,1,1,1,3,2]⟩,⟨[Bfr260,Bfr4,Bfr25,Bfr32,Bfr265,Bfr291,Bfr292,Bfr293],[2,7,3,1,1,1,3,2]⟩,⟨[Bfr84,Bfr153,Bfr122,Bfr67,Bfr87,Bfr310,Bfr98,Bfr260],[7,2,12,3,3,12,16,6]⟩,⟨[Bfr32,Bfr152,Bfr97,Bfr68,Bfr98,Bfr316,Bfr317,Bfr65],[4,6,2,2,8,2,10,5]⟩,⟨[Bfr84,Bfr32,Bfr152,Bfr157,Bfr121,Bfr158,Bfr330,Bfr154],[5,3,3,3,4,1,3,6]⟩,⟨[Bfr32,Bfr152,Bfr165,Bfr97,Bfr65,Bfr98,Bfr316,Bfr331],[10,4,6,2,5,8,2,10]⟩,⟨[Bfr32,Bfr152,Bfr148,Bfr153,Bfr122,Bfr344,Bfr345,Bfr346],[3,2,1,1,3,2,3,3]⟩,⟨[Bfr84,Bfr152,Bfr122,Bfr351,Bfr277,Bfr352,Bfr344,Bfr353],[3,1,(-1),1,(-5),(-1),(-2),3]⟩]
private theorem Bfrk6:FQ.allOk 7 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr4,Bfr25,Bfr2,Bfr32,Bfr40,Bfr41,Bfr42,Bfr43,Bfr44],[14,6,1,2,2,5,(-1),2,(-2)]⟩,⟨[Bfr4,Bfr25,Bfr2,Bfr32,Bfr40,Bfr41,Bfr42,Bfr43,Bfr45],[14,6,1,2,2,5,(-1),2,2]⟩,⟨[Bfr62,Bfr63,Bfr64,Bfr65,Bfr66,Bfr67,Bfr68,Bfr69],[7,2,6,3,4,3,3,6]⟩,⟨[Bfr84,Bfr105,Bfr79,Bfr106,Bfr107,Bfr67,Bfr87,Bfr108,Bfr109],[29,10,12,(-10),2,5,5,10,18]⟩,⟨[Bfr62,Bfr64,Bfr117,Bfr65,Bfr66,Bfr67,Bfr68,Bfr118,Bfr69],[22,(-2),4,9,12,10,10,2,18]⟩,⟨[Bfr32,Bfr79,Bfr148,Bfr106,Bfr149,Bfr150,Bfr141,Bfr151,Bfr16],[14,2,14,(-5),4,5,3,2,9]⟩,⟨[Bfr84,Bfr32,Bfr152,Bfr105,Bfr79,Bfr106,Bfr107,Bfr89,Bfr163],[7,5,5,5,6,(-5),1,9,5]⟩,⟨[Bfr32,Bfr326,Bfr148,Bfr327,Bfr106,Bfr150,Bfr328],[3,1,3,1,2,2,1]⟩]
private theorem Bfrk7:FQ.allOk 8 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr62,Bfr79,Bfr64,Bfr65,Bfr67,Bfr68,Bfr80,Bfr81,Bfr82,Bfr83],[43,20,(-10),20,21,1,1,30,2,70]⟩,⟨[Bfr32,Bfr79,Bfr165,Bfr64,Bfr65,Bfr181,Bfr182,Bfr183,Bfr184,Bfr185],[21,118,21,(-59),20,1,64,19,1,119]⟩,⟨[Bfr5,Bfr32,Bfr165,Bfr64,Bfr65,Bfr66,Bfr181,Bfr201,Bfr72,Bfr202],[19,21,21,60,20,120,1,1,100,55]⟩,⟨[Bfr62,Bfr64,Bfr66,Bfr67,Bfr68,Bfr80,Bfr81,Bfr218,Bfr219,Bfr220],[43,20,40,21,1,1,20,40,2,30]⟩,⟨[Bfr62,Bfr64,Bfr66,Bfr67,Bfr68,Bfr80,Bfr218,Bfr225,Bfr226,Bfr81],[43,20,40,21,1,1,40,30,2,20]⟩,⟨[Bfr260,Bfr3,Bfr4,Bfr32,Bfr265,Bfr305,Bfr306,Bfr307,Bfr308,Bfr291],[4,1,2,1,1,4,(-2),2,1,1]⟩,⟨[Bfr260,Bfr4,Bfr32,Bfr265,Bfr305,Bfr306,Bfr314,Bfr307,Bfr315,Bfr291],[7,5,2,2,4,(-2),1,2,2,1]⟩,⟨[Bfr260,Bfr3,Bfr32,Bfr265,Bfr318,Bfr307,Bfr319,Bfr320,Bfr321,Bfr291],[8,5,1,1,4,4,5,6,4,4]⟩,⟨[Bfr32,Bfr165,Bfr63,Bfr64,Bfr117,Bfr181,Bfr65,Bfr66,Bfr332,Bfr233],[228,228,5,30,30,3,60,160,3,43]⟩,⟨[Bfr32,Bfr165,Bfr64,Bfr181,Bfr66,Bfr316,Bfr333,Bfr334,Bfr332,Bfr235],[21,21,5,1,10,5,40,15,1,24]⟩]
private theorem Bfrk8:FQ.allOk 9 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr3,Bfr125,Bfr126,Bfr65,Bfr127,Bfr67,Bfr68,Bfr128,Bfr129,Bfr130,Bfr131],[38,70,60,20,120,40,20,1,70,2,100]⟩,⟨[Bfr62,Bfr125,Bfr126,Bfr132,Bfr127,Bfr67,Bfr68,Bfr128,Bfr129,Bfr133,Bfr134],[497,170,80,20,240,239,59,9,170,18,360]⟩,⟨[Bfr62,Bfr125,Bfr126,Bfr65,Bfr127,Bfr67,Bfr68,Bfr128,Bfr144,Bfr129,Bfr145],[43,70,60,20,120,21,1,1,2,70,100]⟩,⟨[Bfr4,Bfr6,Bfr336,Bfr306,Bfr337,Bfr127,Bfr338,Bfr339,Bfr102,Bfr340,Bfr96],[40,19,40,5,1,10,40,15,5,1,19]⟩]
private theorem Bfrk9:FQ.allOk 10 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11],[1,11188665,10948933,14163175,49621953,6863144,61614179,22103863,1820428,10007959007,4996359144,21692067]⟩,⟨[Bfr211,Bfr1,Bfr3,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr212,Bfr11,Bfr15],[1,10067052,14149832,13673274,66562653,19750934,1566833,10019797037,4996866334,6313435,3384047,16129507]⟩,⟨[Bfr227,Bfr1,Bfr4,Bfr6,Bfr7,Bfr13,Bfr228,Bfr229,Bfr212,Bfr11,Bfr230,Bfr54],[1,2033175,4212742,27581915,4949441,2843370,1053123,9898282,175,2528407,1193962,5002106246]⟩,⟨[Bfr227,Bfr1,Bfr2,Bfr4,Bfr5,Bfr7,Bfr20,Bfr10,Bfr33,Bfr229,Bfr230,Bfr231,Bfr232],[1,2033175,47263471,162118661,32531706,32531356,5002106071,175,1053123,62533705,(-25965792),1053123,81270461]⟩,⟨[Bfr227,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr228,Bfr212,Bfr230,Bfr233,Bfr234],[1,2033175,2529007,32531356,5002106246,30540118,1053123,15270234,8671810,17376130,17376730]⟩,⟨[Bfr227,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr212,Bfr11,Bfr230,Bfr231,Bfr235,Bfr30],[1,2033175,32531356,5002106246,25482104,14847723,12741227,2529007,(-23552643),14847723,14848323,13794600]⟩,⟨[Bfr227,Bfr1,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr33,Bfr230,Bfr231,Bfr46,Bfr149,Bfr238],[6,12199050,50964908,162118661,33069475,30012636426,1050,5051955,8857475,5051955,1266783,61083395,30538009]⟩,⟨[Bfr227,Bfr1,Bfr4,Bfr6,Bfr20,Bfr10,Bfr33,Bfr229,Bfr11,Bfr230,Bfr231,Bfr46,Bfr146],[1,2033175,15901871,32531356,5002106071,175,1052948,13794775,16323782,(-9757868),1052948,175,14848323]⟩,⟨[Bfr227,Bfr1,Bfr4,Bfr6,Bfr7,Bfr20,Bfr10,Bfr33,Bfr229,Bfr230,Bfr239,Bfr240,Bfr16],[2,4066350,40656496,47263471,17799241,10004212142,350,2106246,30540468,30931769,33493636,17799941,20750509]⟩,⟨[Bfr227,Bfr1,Bfr6,Bfr20,Bfr10,Bfr33,Bfr246,Bfr230,Bfr240,Bfr18,Bfr19,Bfr238,Bfr49],[2,4066350,65062712,10004212142,350,22325171,2529007,(-7510558),9898082,9899282,61080936,30540468,20218925]⟩,⟨[Bfr227,Bfr1,Bfr17,Bfr6,Bfr7,Bfr20,Bfr10,Bfr229,Bfr230,Bfr18,Bfr19,Bfr50],[1,2033175,13587449,30425460,2105896,5002106071,175,1682785,6565914,11059042,20434099,1053123]⟩,⟨[Bfr227,Bfr1,Bfr25,Bfr6,Bfr20,Bfr228,Bfr247,Bfr22,Bfr248,Bfr249,Bfr250,Bfr251],[1,2033175,6175913,32531356,5002106246,1053123,8704920,6954715,350,15270234,6565914,8671810]⟩,⟨[Bfr227,Bfr1,Bfr2,Bfr4,Bfr25,Bfr6,Bfr9,Bfr10,Bfr228,Bfr33,Bfr11,Bfr246,Bfr252],[1,2033175,600,14848923,14847723,32531356,10004212142,5002106246,175,1052948,15270834,1052948,4352460]⟩,⟨[Bfr227,Bfr1,Bfr17,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr228,Bfr229,Bfr253,Bfr254],[3,6099525,7585221,16110997,80217338,17376730,30012636426,15006318738,3159369,38225481,11059042,9848871]⟩]
private theorem Bfrk10:FQ.allOk 12 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr12,Bfr1,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr13,Bfr9,Bfr10,Bfr14,Bfr15,Bfr16],[1,11188665,62890519,10283235,47451004,36267038,1820428,10743084,10007959007,4996359144,50,7528892,28326350]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr14,Bfr15,Bfr18,Bfr19],[1,11188665,10743084,21026319,68477323,15240719,1820428,10007959007,4996359144,50,28555211,13726288,21214757]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr6,Bfr7,Bfr20,Bfr9,Bfr21,Bfr14,Bfr15,Bfr22,Bfr23,Bfr24],[1,11188665,10743084,17804031,61614179,22103863,4996359144,15240719,1820428,50,21692067,(-6237819),1820428,10504000]⟩,⟨[Bfr12,Bfr17,Bfr4,Bfr25,Bfr7,Bfr9,Bfr10,Bfr26,Bfr14,Bfr27,Bfr28,Bfr29,Bfr30,Bfr31],[2,40400280,183402180,4314050,4285614,20015918014,9992718288,22377330,185527900,81575235,(-81575235),41653123,3640856,100489347]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr4,Bfr32,Bfr6,Bfr7,Bfr9,Bfr10,Bfr33,Bfr28,Bfr30,Bfr34,Bfr35],[1,11188665,43145050,6237819,39496098,101110277,22103863,10007959007,4996359144,21692067,21692067,23512495,53888134,43384084]⟩,⟨[Bfr12,Bfr4,Bfr25,Bfr7,Bfr9,Bfr10,Bfr36,Bfr27,Bfr37,Bfr28,Bfr29,Bfr30,Bfr38,Bfr39],[1,192190437,22357165,35639256,10007959007,4996359144,13296309,24039393,66992898,(-24039393),37574786,1820428,(-59267501),(-11188665)]⟩,⟨[Bfr12,Bfr17,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr26,Bfr14,Bfr28,Bfr29,Bfr46,Bfr47],[1,10743084,85230015,41866130,41851912,10007959007,4996359144,37552080,11188665,86292875,(-37552080),19748049,35731652,44852111]⟩,⟨[Bfr12,Bfr17,Bfr4,Bfr32,Bfr6,Bfr7,Bfr9,Bfr10,Bfr26,Bfr14,Bfr29,Bfr48,Bfr49],[1,10743084,35160575,25034720,79418210,29334552,10007959007,4996359144,11188665,11188715,7230689,17734689,1820428]⟩,⟨[Bfr12,Bfr17,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr26,Bfr14,Bfr28,Bfr29,Bfr50],[5,53715420,89704222,246741631,254182761,164407449,50039795035,24981795720,53204067,55943325,162351709,(-53204067),53888134,44101927]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr6,Bfr9,Bfr21,Bfr36,Bfr51,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr54],[1,11188665,18158257,83718042,15240719,1820428,6120260,4540163,11800061,15240719,22103863,66402296,76057373,4996359144]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr51,Bfr28,Bfr55,Bfr53,Bfr35,Bfr19,Bfr56,Bfr30,Bfr57],[4,44754660,334872168,19985436576,60962876,106046771,326739977,16674983,88415452,229292670,262010600,8599664,7281712,54474771]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr30,Bfr58],[1,11188665,153664365,83703824,83718042,4996359144,15240719,88003656,88003656,22103863,176007262,82177633,89824084,164407449]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr56,Bfr59,Bfr46],[3,33565995,120020338,251154126,14989077432,45722157,64803930,99603519,66311589,199206888,180987332,98861882,65545567,59342646]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr51,Bfr28,Bfr35,Bfr19,Bfr70,Bfr71,Bfr30,Bfr72],[18,201395970,845807845,1506924756,89934464592,274332942,227975991,788326740,664748616,1490730887,11533493,104398767,32767704,795739068]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr76,Bfr59],[3,33565995,120020338,251154126,14989077432,45722157,5461284,99603519,66311589,199206888,180987332,98861882,59342646,164407449]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr51,Bfr28,Bfr35,Bfr19,Bfr77,Bfr78,Bfr72],[5,55943325,163663118,418590210,24955021508,76203595,9102140,53715420,152044120,142774734,410888165,13387106,62816489,221038630]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr90,Bfr91],[1,11188665,186146734,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,133399088,51221455,164407449,89824084]⟩,⟨[Bfr12,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr92,Bfr67,Bfr93],[28,313282620,138773542784,426740132,50971984,(-193931818),150403176,1071540571,2462774164,2300973724,562256624,142959834,2344105176,905264814]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr67,Bfr94],[2,22377330,142959834,9953241580,30481438,3640856,(-3640856),10743084,30587237,114643940,164355266,19738354,167436084,27240978]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr20,Bfr9,Bfr21,Bfr14,Bfr28,Bfr53,Bfr19,Bfr102,Bfr67,Bfr103],[1,11188665,10743084,167421866,4996359144,15240719,1820428,3640906,(-1820428),22103863,82177633,74583365,83718042,89824084]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr67,Bfr90,Bfr91],[1,11188665,269864776,4996359144,15240719,1820428,88003656,22103863,176007262,133399088,51221455,83718042,164407449,89824084]⟩,⟨[Bfr12,Bfr1,Bfr20,Bfr9,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr104,Bfr67,Bfr92,Bfr93],[28,313282620,138773542784,426740132,(-193931818),150403176,1071540571,2462774164,2300973724,562256624,50971984,2344105176,193931818,905264814]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr20,Bfr9,Bfr33,Bfr28,Bfr52,Bfr35,Bfr19,Bfr77,Bfr104,Bfr67,Bfr94],[9,100697985,1071540571,44911936058,137166471,14203385,14203385,48343878,332374308,739598697,27648119,30587237,753462378,397869534]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr14,Bfr28,Bfr53,Bfr19,Bfr70,Bfr110,Bfr111],[3,33565995,378792034,251154126,14989077432,45722157,5461284,10922718,(-5461284),66311589,310373180,63840281,223750095,269472252]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr70,Bfr77,Bfr94],[2,22377330,167436084,9967927330,30481438,3640856,(-3640856),18085959,30587237,114643940,169250516,4895250,12395479,27240978]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr51,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr114],[6,67131990,75633227,502308252,29978154864,91444314,10922568,164407449,528021936,132623178,398413776,526382113,33316315,45722157]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr116,Bfr59],[3,33565995,120020338,251154126,14989077432,45722157,5461284,99603519,66311589,199206888,180987332,98861882,59342646,164407449]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr20,Bfr9,Bfr21,Bfr14,Bfr28,Bfr19,Bfr116,Bfr72,Bfr67,Bfr103],[1,11188665,10743084,167421866,4996359144,15240719,1820428,64392184,(-32196067),82177633,30375639,44207726,83718042,75991997]⟩,⟨[Bfr12,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr67,Bfr90,Bfr93],[16,179018640,79197053138,243851504,29126848,(-29126848),14464755,602097481,1488990856,1314842128,372346583,1339488672,142959834,496871346]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr20,Bfr9,Bfr33,Bfr28,Bfr35,Bfr19,Bfr77,Bfr104,Bfr67,Bfr94],[9,100697985,96687756,974852815,44815248302,137166471,14203385,14203385,332374308,739598697,75991997,30587237,753462378,397869534]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr136,Bfr102],[1,11188665,10743084,83703824,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,82177633,89824084,164407449]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr146,Bfr67,Bfr110],[5,55943325,387988910,24981795720,76203595,9102140,(-9102140),89824084,110519315,341091806,410888165,139553237,418590210,13620489]⟩]
private theorem Bfrk11:FQ.allOk 13 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr12,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr147,Bfr146,Bfr67,Bfr93],[20,223773300,99927182880,304814380,36408560,(-218845102),669687464,1126836809,2241058652,1643552660,182436542,1124513248,1674360840,1369519098]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr146,Bfr67,Bfr94],[2,22377330,182436542,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,164355266,39476708,167436084,27240978]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr161,Bfr100,Bfr102,Bfr162],[1,11188665,83718042,4996359144,15240719,88003656,88003656,22103863,176007262,40325721,41851912,114812652,279220101,89824084]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr90,Bfr77,Bfr164],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr167,Bfr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr52,Bfr35,Bfr19,Bfr161,Bfr72,Bfr168,Bfr169,Bfr146],[1,11188665,83718042,4996359144,15240719,8759186,35036694,62223686,19953947,44207726,1820428,2840677,66637129]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr161,Bfr170,Bfr168,Bfr171],[1,11188665,83718042,4996359144,15240719,88003656,88003656,22103863,176007262,40325721,41851912,114812652,89824084,279220101]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr161,Bfr72,Bfr170,Bfr172],[29,324471285,2427823218,144894415176,441980851,637964520,(-637964520),381609298,250506702,2123469154,259682203,1282024054,1230715769,585172108]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr173,Bfr174],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,263964888,250344399]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr175,Bfr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr161,Bfr72,Bfr146],[2,22377330,167436084,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,156855037,7500229,27240978,61977395]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr161,Bfr147,Bfr187,Bfr72],[29,324471285,2427823218,144894415176,441980851,52792412,(-637964520),381609298,250506702,2123469154,259682203,585172108,1230715769,1282024054]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr110,Bfr77,Bfr169],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr171,Bfr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr161,Bfr146,Bfr72],[2,22377330,167436084,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,156855037,7500229,61977395,27240978]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr161,Bfr191,Bfr170,Bfr72],[29,324471285,2427823218,144894415176,441980851,52792412,(-637964520),381609298,250506702,2123469154,259682203,585172108,1230715769,1282024054]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr173,Bfr77,Bfr174],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[Bfr12,Bfr1,Bfr25,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr175,Bfr146],[5,55943325,30601300,418590210,24981795720,76203595,9102140,(-9102140),89824084,110519315,341091806,380286865,13620489,125932748]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr173,Bfr192],[1,11188665,153664365,83703824,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,82177633,164407449,89824084]⟩,⟨[Bfr12,Bfr1,Bfr25,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr193,Bfr31],[7,78320655,182395057,586026294,34974514008,106685033,12742996,(-152296233),153664365,154727041,310064644,392848374,139553237,232127142]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr34,Bfr77,Bfr47],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,263964888,89824084,250344399]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr48,Bfr149],[5,55943325,418590210,24802147552,76203595,9102140,210249468,(-9102140),110519315,341091806,200638697,89824084,13620489,263964888]⟩,⟨[Bfr12,Bfr1,Bfr25,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr48,Bfr146],[5,55943325,30601300,418590210,24981795720,76203595,9102140,(-9102140),89824084,110519315,341091806,380286865,13620489,125932748]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr34,Bfr194],[1,11188665,153664365,83703824,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,82177633,164407449,89824084]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr200],[12,134263980,1004616504,59847360186,182888628,40005788,200553314,(-40005788),164735161,265246356,796827552,785578282,54474771,18160652]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr203,Bfr204],[12,134263980,1004616504,59956309728,182888628,21845136,454768912,(-76322302),291842960,428670669,1014726636,531362684,54477166,326848626]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr198,Bfr77,Bfr199],[7,78320655,586026294,34860821780,106685033,143791052,143791052,37600794,154727041,665369386,575243431,300829971,56846114,156534048]⟩,⟨[Bfr12,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr161,Bfr198,Bfr206],[1,11188665,76541768,83718042,4996359144,15240719,1820428,88003656,22103863,176007262,78596605,3581028,164407449,89824084]⟩,⟨[Bfr12,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr205],[2,22377330,39476708,15000458,167436084,9992718288,30481438,3640856,(-3640856),30481438,30587237,114643940,164355266,27240978]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr55,Bfr53,Bfr35,Bfr22,Bfr23],[1,11188665,10743084,28901341,83718042,4996359144,15240719,1820428,33201173,54802483,22103863,66402296,(-137032299),35021601]⟩,⟨[Bfr12,Bfr4,Bfr207,Bfr32,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr51,Bfr27,Bfr28,Bfr38,Bfr39],[3,18713457,5009531,37656093,217213445,61026404,30023877021,14989077432,5461284,26944067,5285185,65076201,(-11190011),(-33565995)]⟩,⟨[Bfr12,Bfr4,Bfr207,Bfr32,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr51,Bfr27,Bfr28,Bfr208,Bfr209],[3,18713457,5009531,37656093,217213445,61026404,30023877021,14989077432,5461284,26944067,5285185,65076201,(-1346),11188665]⟩]
private theorem Bfrk12:FQ.allOk 13 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr12,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr26,Bfr51,Bfr27,Bfr28,Bfr55,Bfr210],[6,80321717,77503162,354105173,117043277,60047754042,29978154864,10922568,44751968,48878603,15579901,120133340,10019062,22380022]⟩,⟨[Bfr213,Bfr1,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr13,Bfr9,Bfr10,Bfr14,Bfr15,Bfr16],[1,10067052,50877638,10765835,52412821,33900766,1566833,9697432,10007170167,4996866334,50,5363722,28299664]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr14,Bfr15,Bfr19,Bfr18],[1,10067052,9697432,20463267,72876088,13437499,1566833,10007170167,4996866334,50,25826989,30975430,12626870]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr9,Bfr14,Bfr22,Bfr24,Bfr214,Bfr30,Bfr215],[1,10067052,9697432,76298920,86313587,4996866334,13437499,50,84725426,28960655,39264488,1566833,39027108]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr6,Bfr7,Bfr20,Bfr9,Bfr14,Bfr15,Bfr22,Bfr30,Bfr216],[1,10067052,9697432,26730599,76009754,10303833,4996866334,13437499,50,28960655,43510094,1566833,18894202]⟩,⟨[Bfr213,Bfr17,Bfr4,Bfr25,Bfr6,Bfr9,Bfr10,Bfr26,Bfr14,Bfr27,Bfr28,Bfr29,Bfr30,Bfr31],[1,20001265,75274722,2467436,7547231,10007170167,4996866334,10067052,88833458,39383178,(-39383178),19632244,1566833,49687011]⟩,⟨[Bfr213,Bfr1,Bfr2,Bfr32,Bfr6,Bfr7,Bfr9,Bfr10,Bfr33,Bfr36,Bfr28,Bfr30,Bfr34,Bfr35],[1,10067052,33055087,42518742,109081395,19750934,10007170167,4996866334,19513554,5721690,19513554,21080387,48474209,39027058]⟩,⟨[Bfr213,Bfr4,Bfr25,Bfr7,Bfr9,Bfr10,Bfr36,Bfr27,Bfr37,Bfr28,Bfr29,Bfr30,Bfr38,Bfr39],[3,614513004,90047796,106921253,30021510501,14990599002,46917458,76009754,236484199,(-76009754),123678205,4700499,(-182220814),(-30201156)]⟩,⟨[Bfr213,Bfr17,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr26,Bfr14,Bfr28,Bfr29,Bfr46,Bfr47],[1,9697432,67872414,48164127,38149460,10007170167,4996866334,35682024,10067052,81431150,(-35682024),18398526,34115191,43518421]⟩,⟨[Bfr213,Bfr17,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr26,Bfr14,Bfr29,Bfr48,Bfr49],[1,9697432,23788016,20296382,60058135,26255452,10007170167,4996866334,10067052,10067102,6504518,15951619,1566833]⟩,⟨[Bfr213,Bfr17,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr26,Bfr14,Bfr28,Bfr29,Bfr50],[5,48487160,87036842,165288386,284339056,147228879,50035850835,24984331670,47854857,50335260,146045224,(-47854857),48474209,40020692]⟩,⟨[Bfr213,Bfr1,Bfr2,Bfr6,Bfr9,Bfr21,Bfr36,Bfr51,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr54],[1,10067052,17525195,86313587,13437499,1566833,4034269,4381898,11578861,13437499,19750934,59380076,80691157,4996866334]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr51,Bfr28,Bfr55,Bfr53,Bfr35,Bfr19,Bfr56,Bfr30,Bfr57],[4,40268208,345254348,19987465336,53749996,96300185,293835427,16295125,79003736,202469914,273721204,4934872,6267332,52575585]⟩,⟨[Bfr213,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr30,Bfr58],[1,10067052,137531447,76298920,86313587,4996866334,13437499,78766356,78766356,19750934,157532662,84725426,80333189,147228879]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr56,Bfr59,Bfr46],[3,30201156,111349310,258940761,14990599002,40312497,58158690,89070189,59252802,178140228,195402553,88455154,58773725,53458191]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr51,Bfr28,Bfr35,Bfr19,Bfr70,Bfr71,Bfr30,Bfr72],[18,181206936,779435375,1553644566,89943594012,241874982,204675429,706760784,594818952,1535098219,10040551,92734497,28202994,711033624]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr76,Bfr59],[3,30201156,111349310,258940761,14990599002,40312497,4700499,89070189,59252802,178140228,195402553,88455154,53458191,147228879]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr51,Bfr28,Bfr35,Bfr19,Bfr77,Bfr78,Bfr72],[1,10067052,30771989,86313587,4992170724,13437499,1566833,9697432,27525463,25652368,84725426,2347805,11089694,39501868]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr90,Bfr91],[3,30201156,503959654,258940761,14990599002,40312497,4700499,236299068,59252802,472597986,391707725,137531447,441686637,240999567]⟩,⟨[Bfr213,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr92,Bfr67,Bfr93],[14,140938728,69402652968,188124986,21935662,(-100183108),67882024,536606725,1178112596,1186155964,276737854,78247446,1208390218,520187298]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr67,Bfr94],[1,10067052,78247446,4979688768,13437499,1566833,(-1566833),4848716,13178087,50616280,84725426,8588783,86313587,13145694]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr20,Bfr9,Bfr21,Bfr14,Bfr28,Bfr53,Bfr19,Bfr102,Bfr67,Bfr103],[1,10067052,9697432,162612507,4996866334,13437499,1566833,3133716,(-1566833),19750934,84725426,66895690,86313587,80333189]⟩,⟨[Bfr213,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr77,Bfr67,Bfr90,Bfr93],[19,191273988,94057325028,255312481,29769827,(-29769827),716021598,1706730032,1610451084,667990,441567659,1639958153,186255178,681507704]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr20,Bfr9,Bfr33,Bfr28,Bfr52,Bfr35,Bfr19,Bfr77,Bfr104,Bfr67,Bfr94],[9,90603468,1073213450,44922623608,120937491,12254677,12254677,43638444,297409476,762528834,24586699,26356174,776822283,355516812]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr14,Bfr28,Bfr53,Bfr19,Bfr70,Bfr110,Bfr111],[1,10067052,114431092,86313587,4996866334,13437499,1566833,3133716,(-1566833),19750934,103791512,19066086,66895690,80333189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr70,Bfr77,Bfr94],[10,100670520,863135870,49845284526,134374990,15668330,(-15668330),72685583,131780870,506162800,863386542,16132282,61689407,131456940]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr51,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr114],[6,60402312,75469741,517881522,29981198004,80624994,9400998,147228879,472598136,118505604,356280456,538033985,29681429,40312497]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr70,Bfr116,Bfr59],[3,30201156,111349310,258940761,14990599002,40312497,4700499,89070189,59252802,178140228,195402553,88455154,53458191,147228879]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr20,Bfr9,Bfr21,Bfr14,Bfr28,Bfr19,Bfr116,Bfr72,Bfr67,Bfr103],[1,10067052,9697432,162612507,4996866334,13437499,1566833,57921360,(-28960655),84725426,27393822,39501868,86313587,68225143]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr136,Bfr102],[1,10067052,9697432,76298920,86313587,4996866334,13437499,1566833,78766356,19750934,157532662,84725426,80333189,147228879]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr146,Bfr67,Bfr94],[1,10067052,95425012,4996866334,13437499,1566833,(-1566833),13437499,13178087,50616280,84725426,17177566,86313587,13145694]⟩,⟨[Bfr213,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr147,Bfr146,Bfr67,Bfr93],[5,50335260,24984331670,67187495,7834165,(-55546671),162612507,280596712,539356436,423627130,47712506,276737854,431567935,363684084]⟩]
private theorem Bfrk13:FQ.allOk 13 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr161,Bfr100,Bfr102,Bfr162],[1,10067052,86313587,4996866334,13437499,78766356,78766356,19750934,157532662,46575966,38149460,104750948,251979827,80333189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr90,Bfr77,Bfr164],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr167,Bfr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr52,Bfr35,Bfr19,Bfr161,Bfr72,Bfr168,Bfr169,Bfr146],[5,50335260,431567935,24984331670,67187495,39264488,157057702,331041050,92586080,197509340,7834165,12254677,307800056]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr161,Bfr170,Bfr168,Bfr171],[1,10067052,86313587,4996866334,13437499,78766356,78766356,19750934,157532662,46575966,38149460,104750948,80333189,251979827]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr161,Bfr72,Bfr170,Bfr172],[29,291944508,2503094023,144909123686,389687471,591090758,(-591090758),345952182,201625762,2215583469,241453885,1145554172,1135040491,545652601]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr173,Bfr174],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,229324883,216179189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr175,Bfr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr161,Bfr72,Bfr146],[2,20134104,172627174,9993732668,26874998,3133666,(-3133666),26874998,26356174,101232560,160339427,9111425,26291388,61689407]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr161,Bfr147,Bfr187,Bfr72],[29,291944508,2503094023,144909123686,389687471,45438157,(-591090758),345952182,201625762,2215583469,241453885,545652601,1135040491,1145554172]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr110,Bfr77,Bfr169],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr171,Bfr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr161,Bfr146,Bfr72],[2,20134104,172627174,9993732668,26874998,3133666,(-3133666),26874998,26356174,101232560,160339427,9111425,61689407,26291388]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr161,Bfr191,Bfr170,Bfr72],[29,291944508,2503094023,144909123686,389687471,45438157,(-591090758),345952182,201625762,2215583469,241453885,545652601,1135040491,1145554172]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr173,Bfr77,Bfr174],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[Bfr213,Bfr1,Bfr25,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr175,Bfr146],[5,50335260,20171345,431567935,24984331670,67187495,7834165,(-7834165),80333189,98754670,305664176,403455785,13145694,112179218]⟩,⟨[Bfr213,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr173,Bfr192],[1,10067052,137531447,76298920,86313587,4996866334,13437499,1566833,78766356,19750934,157532662,84725426,147228879,80333189]⟩,⟨[Bfr213,Bfr1,Bfr25,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr193,Bfr31],[7,70469364,153564795,604195109,34978064338,94062493,10967831,(-136292743),137531447,138256538,277539952,439513187,125324912,207180870]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr34,Bfr77,Bfr47],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,229324883,80333189,216179189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr53,Bfr35,Bfr19,Bfr77,Bfr48,Bfr149],[5,50335260,431567935,24823665292,67187495,7834165,180837723,(-7834165),98754670,305664176,242789407,80333189,13145694,229324883]⟩,⟨[Bfr213,Bfr1,Bfr25,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr48,Bfr146],[5,50335260,20171345,431567935,24984331670,67187495,7834165,(-7834165),80333189,98754670,305664176,403455785,13145694,112179218]⟩,⟨[Bfr213,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr34,Bfr194],[1,10067052,137531447,76298920,86313587,4996866334,13437499,1566833,78766356,19750934,157532662,84725426,147228879,80333189]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr77,Bfr200],[12,120804624,1035763044,59857244838,161249988,36329588,171089990,(-36329588),143729587,237011208,712560912,845615122,52575585,17527592]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr203,Bfr204],[4,40268208,345254348,19987465336,53749996,6267332,138814240,(-23793326),88801984,131579321,307621084,200087464,17525994,105151170]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr198,Bfr77,Bfr199],[7,70469364,604195109,34873953658,94062493,121382732,121382732,33941012,138256538,586750522,593077982,256634985,52055340,132350563]⟩,⟨[Bfr213,Bfr1,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr161,Bfr198,Bfr206],[3,30201156,209501896,258940761,14990599002,40312497,4700499,236299068,59252802,472597986,244478846,9697432,441686637,240999567]⟩,⟨[Bfr213,Bfr1,Bfr2,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr205],[1,10067052,17177566,9111425,86313587,4996866334,13437499,1566833,(-1566833),13437499,13178087,50616280,84725426,13145694]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr55,Bfr53,Bfr35,Bfr22,Bfr23],[1,10067052,9697432,27222627,86313587,4996866334,13437499,1566833,29690063,49076293,19750934,59380076,(-111579746),31256896]⟩,⟨[Bfr213,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr51,Bfr27,Bfr28,Bfr55,Bfr38,Bfr39],[3,39987323,1294774,192525287,52090130,30021510501,14990599002,4700499,21929624,7162672,53925701,4614961,(-10068400),(-30201156)]⟩,⟨[Bfr213,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr51,Bfr27,Bfr28,Bfr55,Bfr208,Bfr209],[3,39987323,1294774,192525287,52090130,30021510501,14990599002,4700499,21929624,7162672,53925701,4614961,(-1348),10067052]⟩,⟨[Bfr213,Bfr3,Bfr4,Bfr6,Bfr7,Bfr9,Bfr10,Bfr21,Bfr26,Bfr51,Bfr27,Bfr28,Bfr55,Bfr210],[3,39987323,1294774,192525287,52090130,30021510501,14990599002,4700499,20132756,21929624,7162672,53925701,4614961,10068400]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr256,Bfr6,Bfr7,Bfr9,Bfr10,Bfr228,Bfr14,Bfr19,Bfr257],[1,2033175,2137994,12741827,11059042,30425460,2105896,10004212142,5002106246,1053123,26858,9375057,3282957]⟩]
private theorem Bfrk14:FQ.allOk 13 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr255,Bfr1,Bfr3,Bfr7,Bfr9,Bfr10,Bfr263,Bfr228,Bfr14,Bfr15,Bfr19,Bfr234,Bfr67],[1,2033175,15762779,4243890,10006350136,5002106246,2137994,1053123,26858,4427920,13564908,217140,28287466]⟩,⟨[Bfr255,Bfr1,Bfr6,Bfr13,Bfr9,Bfr10,Bfr228,Bfr14,Bfr36,Bfr19,Bfr264,Bfr234,Bfr96],[1,2033175,39488283,6565914,10004212142,5002106246,1053123,26858,4427920,26112548,8671810,8704920,6956927]⟩,⟨[Bfr255,Bfr1,Bfr4,Bfr25,Bfr6,Bfr7,Bfr9,Bfr10,Bfr228,Bfr14,Bfr36,Bfr269,Bfr238],[3,6099525,5051955,22521379,80217338,17376730,30012636426,15006318738,3159369,80574,4645060,4319350,11059042]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr228,Bfr14,Bfr22,Bfr24,Bfr214,Bfr248,Bfr84],[1,2033175,2137994,2529007,32531356,5002106246,1053123,26858,30540468,6565914,8671810,350,8638700]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr228,Bfr14,Bfr22,Bfr24,Bfr248,Bfr273,Bfr274],[1,2033175,2137994,2529007,32531356,5002106246,1053123,26858,30540468,6565914,350,8671810,8704920]⟩,⟨[Bfr255,Bfr1,Bfr25,Bfr6,Bfr7,Bfr20,Bfr228,Bfr14,Bfr36,Bfr215,Bfr22,Bfr248,Bfr238],[1,2033175,10386693,23859546,8671810,5002106246,1053123,26858,4427920,8638700,(-18961385),350,6565914]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr3,Bfr6,Bfr9,Bfr10,Bfr278,Bfr228,Bfr14,Bfr216,Bfr279,Bfr269],[1,2033175,4243890,2529007,32531356,10034752610,5002106246,30540468,1053123,26858,17376730,2105896,4335905]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr6,Bfr9,Bfr10,Bfr278,Bfr228,Bfr14,Bfr15,Bfr279,Bfr280],[1,2033175,4243890,14847723,32531356,10019904887,5002106246,15692745,1053123,26858,17376730,2105896,4352460]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr6,Bfr7,Bfr9,Bfr10,Bfr228,Bfr14,Bfr15,Bfr216,Bfr19],[1,2033175,2137994,8248699,30425460,2105896,10004212142,5002106246,1053123,26858,6565914,4493128,13868185]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr3,Bfr6,Bfr20,Bfr228,Bfr14,Bfr216,Bfr22,Bfr214,Bfr248,Bfr269],[1,2033175,2137994,2529007,32531356,5002106246,1053123,26858,11059042,30540468,2105896,350,3282957]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr3,Bfr6,Bfr9,Bfr10,Bfr278,Bfr228,Bfr14,Bfr282,Bfr283,Bfr269],[1,2033175,4243890,2529007,32531356,10034752610,5002106246,30540468,1053123,26858,17376730,2105896,4335905]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr6,Bfr9,Bfr10,Bfr278,Bfr228,Bfr14,Bfr15,Bfr283,Bfr280],[1,2033175,4243890,14847723,32531356,10019904887,5002106246,15692745,1053123,26858,17376730,2105896,4352460]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr6,Bfr7,Bfr9,Bfr10,Bfr228,Bfr14,Bfr15,Bfr282,Bfr19],[1,2033175,2137994,8248699,30425460,2105896,10004212142,5002106246,1053123,26858,6565914,4493128,13868185]⟩,⟨[Bfr255,Bfr1,Bfr3,Bfr6,Bfr20,Bfr228,Bfr14,Bfr36,Bfr284,Bfr285,Bfr22,Bfr214,Bfr248],[1,2033175,6956927,32531356,5002106246,1053123,26858,4427920,6565914,8638700,26112548,8671810,350]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr6,Bfr9,Bfr10,Bfr278,Bfr228,Bfr14,Bfr15,Bfr286,Bfr287],[1,2033175,4243890,6142803,32531356,10028609807,5002106246,24397665,1053123,26858,8671810,8704920,2105896]⟩,⟨[Bfr255,Bfr1,Bfr25,Bfr6,Bfr7,Bfr9,Bfr10,Bfr278,Bfr228,Bfr14,Bfr36,Bfr15,Bfr288],[1,2033175,10386693,28178896,4352460,10006847507,5002106246,2635365,1053123,26858,108570,4319350,2246564]⟩,⟨[Bfr255,Bfr25,Bfr6,Bfr7,Bfr289,Bfr228,Bfr26,Bfr14,Bfr36,Bfr51,Bfr27,Bfr28,Bfr19,Bfr54],[3,32457489,81167192,9687884,350,3159369,6099525,2034527,2398146,5442632,3369496,12958050,4535899,15006318738]⟩,⟨[Bfr255,Bfr25,Bfr6,Bfr20,Bfr10,Bfr228,Bfr26,Bfr14,Bfr36,Bfr27,Bfr28,Bfr19,Bfr29,Bfr290],[1,4699265,22350800,5002106071,175,1053123,2033175,12240589,2952284,5090278,(-5090278),2527807,737818,7196174]⟩,⟨[Bfr255,Bfr1,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr33,Bfr36,Bfr28,Bfr19,Bfr29,Bfr35,Bfr34],[3,6099525,15149518,81270461,16323607,15006318213,525,3159369,9910675,3159369,1266783,3266227,6238164,16324657]⟩,⟨[Bfr255,Bfr4,Bfr25,Bfr7,Bfr20,Bfr10,Bfr228,Bfr36,Bfr27,Bfr37,Bfr28,Bfr29,Bfr38,Bfr39],[1,101267741,34246239,12247716,5002106071,175,1053123,8003826,10141820,39650058,(-10141820),18037076,(-22343673),(-2033175)]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr6,Bfr20,Bfr10,Bfr228,Bfr28,Bfr19,Bfr56,Bfr59,Bfr53,Bfr35,Bfr295],[2,4066350,900759,65062712,10004212142,350,2106246,17376730,58551929,14847723,2529007,8704920,34699744,13164938]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr33,Bfr27,Bfr28,Bfr19,Bfr56,Bfr38,Bfr39],[3,5327399,18527739,72564841,1085533,15006318213,525,3159369,11971847,2072786,20864145,10885264,(-2034527),(-6099525)]⟩,⟨[Bfr255,Bfr4,Bfr6,Bfr20,Bfr10,Bfr228,Bfr36,Bfr51,Bfr27,Bfr55,Bfr208,Bfr209,Bfr298,Bfr299],[1,18994495,23826436,5002106071,175,1053123,14847723,1450820,4352460,4319350,(-7185588),677725,11182437,21960143]⟩,⟨[Bfr255,Bfr4,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr228,Bfr36,Bfr27,Bfr28,Bfr208,Bfr209,Bfr300],[5,30538009,52281021,118950174,21588522,25010530355,875,5265615,369072,11059042,(-11059042),(-29029624),3388625,10885264]⟩,⟨[Bfr255,Bfr17,Bfr3,Bfr6,Bfr20,Bfr10,Bfr33,Bfr28,Bfr19,Bfr208,Bfr209,Bfr30,Bfr301,Bfr302],[1,2137994,2529007,32531356,5002106071,175,17376730,17376730,30540468,33371152,677725,16323607,32647564,4352460]⟩,⟨[Bfr255,Bfr17,Bfr4,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr21,Bfr28,Bfr208,Bfr209,Bfr46,Bfr303],[1,2137994,58356869,27946441,17293632,15237724,5002106071,175,6565914,(-6565914),(-14514136),677725,7619037,21770528]⟩,⟨[Bfr255,Bfr6,Bfr20,Bfr10,Bfr21,Bfr36,Bfr28,Bfr19,Bfr56,Bfr59,Bfr208,Bfr209,Bfr46,Bfr304],[3,97594068,15006318213,525,4460018,20542349,10777706,57014370,1173039,14064685,17408488,2033175,7619387,26114760]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr228,Bfr26,Bfr27,Bfr28,Bfr19,Bfr56,Bfr210],[3,8486768,18527739,75724210,4244902,15006318213,525,3159369,4064998,8812478,2072786,20864145,10885264,2034527]⟩,⟨[Bfr255,Bfr17,Bfr3,Bfr207,Bfr20,Bfr10,Bfr228,Bfr26,Bfr14,Bfr28,Bfr19,Bfr67,Bfr309,Bfr53],[1,2137994,35060363,15270834,5002106071,175,1053123,2033175,32601701,(-15270834),30540468,32531356,32647564,4352460]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr3,Bfr4,Bfr7,Bfr20,Bfr10,Bfr33,Bfr14,Bfr28,Bfr311,Bfr67,Bfr29],[1,2033175,34787308,18736756,18432103,16324307,5002106071,175,1053123,30569926,(-15271534),16324657,16207049,11971847]⟩,⟨[Bfr255,Bfr1,Bfr3,Bfr20,Bfr10,Bfr33,Bfr28,Bfr19,Bfr70,Bfr67,Bfr312,Bfr35,Bfr59,Bfr53],[3,6099525,68257187,15006318213,525,3159369,52131240,73159453,30509920,97594068,48972921,104181906,48971871,13057380]⟩,⟨[Bfr255,Bfr1,Bfr3,Bfr20,Bfr10,Bfr33,Bfr28,Bfr19,Bfr70,Bfr67,Bfr35,Bfr58,Bfr49,Bfr53],[3,6099525,166200229,15006318213,525,52130190,52130190,122130974,30509570,97594068,104179806,97942692,48970821,13057380]⟩]
private theorem Bfrk15:FQ.allOk 13 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr255,Bfr1,Bfr3,Bfr20,Bfr10,Bfr21,Bfr28,Bfr52,Bfr19,Bfr67,Bfr35,Bfr50,Bfr100,Bfr53],[1,2033175,13267813,5002106071,175,4415820,(-4415820),4358510,30540468,32531356,8575542,5468943,6579026,4352460]⟩,⟨[Bfr255,Bfr1,Bfr3,Bfr20,Bfr10,Bfr33,Bfr28,Bfr52,Bfr19,Bfr70,Bfr67,Bfr35,Bfr90,Bfr53],[5,10165875,119205514,25010530355,875,5265615,5265615,16323607,165463207,12760867,162656780,75691368,16325357,21762300]⟩,⟨[Bfr255,Bfr3,Bfr7,Bfr20,Bfr10,Bfr228,Bfr51,Bfr27,Bfr28,Bfr19,Bfr70,Bfr67,Bfr38,Bfr39],[9,143730613,29062602,45018954639,1575,9478107,16327896,10109538,38874150,120574148,2398496,243500526,(-6103581),(-18298575)]⟩,⟨[Bfr255,Bfr3,Bfr7,Bfr20,Bfr10,Bfr228,Bfr51,Bfr27,Bfr28,Bfr19,Bfr70,Bfr67,Bfr208,Bfr209],[9,143730613,29062602,45018954639,1575,9478107,16327896,10109538,38874150,120574148,2398496,243500526,(-4056),6099525]⟩,⟨[Bfr255,Bfr3,Bfr7,Bfr20,Bfr10,Bfr228,Bfr26,Bfr51,Bfr27,Bfr28,Bfr19,Bfr70,Bfr67,Bfr210],[9,143730613,29062602,45018954639,1575,9478107,12194994,16327896,10109538,38874150,120574148,2398496,243500526,6103581]⟩,⟨[Bfr255,Bfr4,Bfr25,Bfr7,Bfr20,Bfr10,Bfr33,Bfr26,Bfr14,Bfr36,Bfr37,Bfr28,Bfr329,Bfr29],[1,162118661,32139993,32531356,5002106071,175,1053123,2033175,65017199,30393712,16207049,(-31478583),32531706,28178896]⟩,⟨[Bfr255,Bfr1,Bfr6,Bfr20,Bfr10,Bfr36,Bfr51,Bfr28,Bfr19,Bfr46,Bfr53,Bfr35,Bfr58,Bfr78],[3,6099525,97594068,15006318213,525,44543169,17376730,52130190,47078235,3159369,13057380,34672886,33580421,39898109]⟩,⟨[Bfr255,Bfr1,Bfr2,Bfr3,Bfr20,Bfr10,Bfr33,Bfr28,Bfr52,Bfr19,Bfr53,Bfr35,Bfr102,Bfr67],[5,10165875,21957244,93683780,25010530355,875,5265615,5265615,16323607,152702340,21762300,75691368,16325357,162656780]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr6,Bfr20,Bfr10,Bfr33,Bfr28,Bfr19,Bfr53,Bfr35,Bfr341,Bfr102,Bfr96],[1,2033175,2137994,35060363,5002106071,175,1053123,1053123,30540468,4352460,2079388,16323607,16323957,2529007]⟩,⟨[Bfr255,Bfr1,Bfr25,Bfr6,Bfr20,Bfr10,Bfr33,Bfr36,Bfr28,Bfr52,Bfr19,Bfr35,Bfr338,Bfr342],[4,8132700,21293059,130125424,20008424284,700,4212492,6686098,4212492,7619037,94182715,38793700,34819680,7620437]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr21,Bfr51,Bfr28,Bfr19,Bfr46,Bfr38,Bfr39],[3,971350,34855635,84536688,13057380,15006318213,525,3369846,5442632,12958050,4536249,6529215,(-2034527),(-6099525)]⟩,⟨[Bfr255,Bfr6,Bfr7,Bfr20,Bfr10,Bfr21,Bfr36,Bfr28,Bfr19,Bfr329,Bfr46,Bfr208,Bfr209,Bfr343],[1,28178896,4352460,5002106071,175,14879821,6175913,(-23193728),6954715,8313907,15932944,(-47769764),677725,35826985]⟩,⟨[Bfr255,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr33,Bfr36,Bfr28,Bfr52,Bfr19,Bfr208,Bfr209,Bfr350],[5,26337939,140894480,21762300,25010530355,875,5265615,20872761,5265615,3266227,18442440,16684598,3388625,25030277]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr10,Bfr21,Bfr26,Bfr51,Bfr28,Bfr19,Bfr46,Bfr210],[3,971350,34855635,84536688,13057380,15006318213,525,3369846,4064998,5442632,12958050,4536249,6529215,2034527]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr228,Bfr26,Bfr14,Bfr28,Bfr22,Bfr23,Bfr248,Bfr29],[5,10689970,52650093,130009216,32647564,25010531230,5265615,10165875,32418249,(-11059042),(-30538009),(-11059042),1750,10885264]⟩,⟨[Bfr255,Bfr1,Bfr17,Bfr25,Bfr6,Bfr20,Bfr228,Bfr28,Bfr55,Bfr22,Bfr23,Bfr248,Bfr53,Bfr35],[3,6099525,6413982,25060543,97594068,15006318738,3159369,19482626,32647564,(-64029395),19482626,1050,13057380,38884678]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr228,Bfr28,Bfr55,Bfr22,Bfr23,Bfr248,Bfr38,Bfr39],[3,6413982,29413003,84536688,13057380,15006318738,3159369,2072786,10885264,(-33562175),2072786,1050,(-2034527),(-6099525)]⟩,⟨[Bfr255,Bfr3,Bfr6,Bfr7,Bfr20,Bfr228,Bfr36,Bfr28,Bfr22,Bfr23,Bfr248,Bfr208,Bfr209,Bfr350],[1,2571357,28178896,4352460,5002106246,1053123,8747270,4319350,4383358,4319350,350,7256392,677725,10885264]⟩,⟨[Bfr255,Bfr17,Bfr25,Bfr6,Bfr7,Bfr20,Bfr228,Bfr26,Bfr28,Bfr55,Bfr22,Bfr23,Bfr248,Bfr210],[3,6413982,29413003,84536688,13057380,15006318738,3159369,4064998,2072786,10885264,(-33562175),2072786,1050,2034527]⟩]
private theorem Bfrk16:FQ.allOk 13 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr12,Bfr1,Bfr17,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr99,Bfr72,Bfr67,Bfr100,Bfr101],[40,447546600,9384486398,199854365760,609628760,72817120,(-1595385970),1278472174,1923114756,6332243020,152256885,7858584440,3348721680,5421431986,304513770]⟩,⟨[Bfr12,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr99,Bfr72,Bfr119,Bfr67,Bfr120],[204,2282487660,1019257265376,3109106676,371367312,635288742,6718360808,9835078411,28144010516,22386803372,281128312,593351762,562256624,17078480568,3817939174]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr6,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr99,Bfr72,Bfr136,Bfr137],[118,1320262470,12550540204,9878728956,589570378992,1798404842,214810504,3505105990,1826060474,14314447976,17164449314,373374431,20151488908,7453660804,746748862]⟩,⟨[Bfr12,Bfr1,Bfr17,Bfr20,Bfr9,Bfr28,Bfr52,Bfr35,Bfr19,Bfr99,Bfr72,Bfr142,Bfr67,Bfr104,Bfr143],[2,22377330,202794812,9992718288,30481438,(-77266210),63878098,100979872,318887686,7726621,397480292,15453242,167436084,3640856,268386468]⟩,⟨[Bfr12,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr196,Bfr197,Bfr198,Bfr77,Bfr199],[70,783206550,5860262940,348183865982,1066850330,3291092510,3385094495,1923278350,9892733686,5752434310,18800397,18800397,6362827689,780637049,3418522470]⟩,⟨[Bfr12,Bfr1,Bfr4,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr52,Bfr53,Bfr35,Bfr196,Bfr197,Bfr205],[11,123075315,947482911,920898462,54959950584,167647909,20024708,1851436874,116168207,440033739,644905006,1992470820,27238583,27238583,286018294]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr53,Bfr35,Bfr19,Bfr99,Bfr119,Bfr67,Bfr120],[259,2607366468,503289790,1294188380506,3480312241,405809747,832260099,8277854229,12389173586,34775924164,29217567014,363684084,727368168,22355219033,4874910686]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr99,Bfr72,Bfr67,Bfr101,Bfr222],[59,593956068,19631185022,294815113706,792812441,92443147,5068722207,1694350213,16914842316,16222668614,561193424,24778347172,5092501633,1122386848,10773099594]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr20,Bfr9,Bfr21,Bfr28,Bfr52,Bfr35,Bfr19,Bfr99,Bfr72,Bfr67,Bfr222,Bfr137],[59,593956068,19631185022,294815113706,792812441,92443147,5068722207,1694350213,16914842316,16222668614,561193424,24778347172,5092501633,10773099594,1122386848]⟩,⟨[Bfr213,Bfr1,Bfr20,Bfr9,Bfr21,Bfr28,Bfr53,Bfr35,Bfr19,Bfr99,Bfr77,Bfr67,Bfr90,Bfr224,Bfr93],[281,2828841612,1391064169432,3775937219,440280073,(-443620023),10577277502,25223286748,23814524606,333995,6527635211,24254117947,2738338192,667990,10041170296]⟩,⟨[Bfr213,Bfr1,Bfr17,Bfr20,Bfr9,Bfr28,Bfr52,Bfr35,Bfr19,Bfr99,Bfr72,Bfr142,Bfr67,Bfr104,Bfr143],[160,1610728320,16307384548,799498613440,2149999840,(-6167400950),4956904186,7492806844,25890870060,616740095,30989902680,1233480190,13810173920,250693280,21361312894]⟩,⟨[Bfr213,Bfr1,Bfr6,Bfr20,Bfr9,Bfr33,Bfr28,Bfr53,Bfr35,Bfr19,Bfr196,Bfr197,Bfr198,Bfr77,Bfr199],[35,352346820,3020975545,174178244008,470312465,1443317170,1485743435,860987750,4395640484,2965389910,8485253,8485253,2797186496,356038841,1498156325]⟩,⟨[Bfr213,Bfr1,Bfr4,Bfr6,Bfr20,Bfr9,Bfr21,Bfr36,Bfr28,Bfr52,Bfr53,Bfr35,Bfr196,Bfr197,Bfr205],[22,221475144,1668626000,1898898914,109931059348,295624978,34470326,3532585372,228419584,821404798,1210032599,3742457260,52577982,52577982,552095178]⟩,⟨[Bfr255,Bfr1,Bfr4,Bfr20,Bfr10,Bfr33,Bfr36,Bfr28,Bfr52,Bfr196,Bfr53,Bfr35,Bfr102,Bfr335,Bfr67],[35,71161125,2669656072,175073712485,6125,36859305,3738572452,325961865,750290881,57820512,1308746340,3652147224,172098011,57820512,1138597460]⟩]
private theorem Bfrk17:FQ.allOk 14 Bfrc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem peakE64denx66:EvenRules53 64 ⟨167421866,83703824,-82177633,44207726,32196067,-10743134,-43795930,-1820428,11188665,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.so h.oddLimit un ut erz
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (0) with d0x0|d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 0 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.so h.oddLimit re un ut hg hw d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hg hw d0x0 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un ya hg hw d1x0 d1x1 d1x2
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
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 3 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.so un ut cm hg la high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 4 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.bi h.so un ut ay high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 5 ζ h.q.hv.1 h.q.hv.2 h.so un ut ie la hw high.eq d0x0 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
   ·rcases step53 r (52) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 6 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d1x0 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 7 ζ h.q.he.2 h.q.hv.1 h.b0 h.bi h.so un ut cm hg d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 8 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d3x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 9 ζ h.q.hc h.q.he.1 h.bi un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 10 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq high.w2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 11 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 12 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ya d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d5x1 d5x2
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d1x0 d2x0 d4x0 d6x0 d7x0
        ·rcases step53 p (146) with d7x0|d7x0
         ·rcases step53 w (87) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 hg high.eq d0x0 d2x0 d3x1 d5x3 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 a (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 17 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 18 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d11x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d6x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d8x0 d10x0 d11x0 d12x0
              ·rcases step53 w (87) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 19 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d6x0 d10x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 a (7) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 20 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d10x0 d11x0 d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 21 ζ h.q.hc h.pay.pole.1 un high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d9x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 22 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d4x0 d9x0 d10x0 d13x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (23) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 w (90) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d10x0 d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d12x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases step53 p (122) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (8) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 1 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d5x3 d6x0 d9x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 0 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d8x0 d9x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 0 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d10x0 d11x0 d12x0
              ·rcases step53 w (87) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 27 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d2x0 d4x0 d6x0 d10x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 p (126) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 28 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 1 h.q.he.2 ay high.eq high.w5 d1x0 d2x0 d3x1 d5x3 d8x0 d12x0 d13x0
              ·rcases step53 a (7) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 20 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d10x0 d11x0 d13x0
               ·rcases step53 k (54) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 21 ζ h.q.hc h.pay.pole.1 un high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d10x0 d13x0 d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 29 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ay high.eq d1x0 d2x0 d7x0 d8x0 d10x0 d14x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 w (90) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 23 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 24 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d7x0 d11x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (158) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 2 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d7x0 d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 hg lm d2x0 d3x1 d4x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d7x0 d10x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (119) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·rcases step53 r (47) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 3 ζ h.q.hc h.q.he.2 h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d9x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 2 h.q.he.2 ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d9x0 d11x0 d12x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk11 31 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 0 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 1 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 2 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 3 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 4 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 5 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 6 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 7 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 8 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 10 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 11 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 12 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 13 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 19 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 2 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 3 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 4 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 5 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 6 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 7 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 8 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 10 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 11 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 12 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 13 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 14 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 15 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 16 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 9 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 19 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 20 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 21 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 22 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 23 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 5 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 26 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 24 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 25 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 28 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 30 ζ h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut ya lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk12 31 ζ h.q.hv.1 h.q.ha h.b0 h.bi h.so un ut ya lm la high.eq d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 0 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya cm lm la high.eq high.w2 d1x1
theorem peakE64gapx66:EvenRules53 64 ⟨162612507,76298920,-84725426,39501868,28960655,-9697482,-39264488,-1566833,10067052,50,0,5000000000,50,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.oddLimit un ut ezr erz hz.hw
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
  ·rcases step53 k (0) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 1 ζ h.q.hc h.q.hv.1 h.q.hr h.bi h.so h.oddLimit re un ut hg hw d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.oddLimit un ut hg hw d0x0 d1x0
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases step53 k (2) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un hg d0x0 d0x2 d0x3 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.pay.pole.1 un hg hw d0x0 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 ya d0x1 d1x0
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
  ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (25) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 5 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi un ut cm hg la high.eq d0x0 d1x0 d2x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 6 ζ h.q.hc h.q.he.1 h.b0 h.bi h.so un ut ay ie high.eq d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 7 ζ h.q.hv.1 h.q.hv.2 h.so un ut ie la hw high.eq d0x0 d1x0 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d0x0 d3x0
   ·rcases step53 r (52) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 8 ζ h.q.he.2 h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d1x0 d2x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 9 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut cm hg d0x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.bi h.so un ut ya cm hg high.eq d0x0 d3x0
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.mains60 high.toHigh53 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 11 ζ h.q.hc h.q.he.1 h.bi un ya ie lm high.eq high.w5 d0x0 d1x0 d2x0 d3x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 12 ζ h.q.hc h.bi h.pay.pole.1 un lm high.eq high.w2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 13 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 14 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d3x2 d4x0
     ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d4x0|d4x0|d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 15 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un lm high.eq d1x0 d2x0 d3x1 d5x0 d6x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ya d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 16 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d5x1 d5x2
       ·rcases step53 r (44) with d6x0|d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 2 h.q.he.2 lm high.eq d0x0 d1x0 d2x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 17 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d1x0 d2x0 d4x0 d6x0 d7x0
        ·rcases step53 p (146) with d7x0|d7x0
         ·rcases step53 w (87) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 0 h.q.he.2 hg high.eq d0x0 d2x0 d3x1 d5x3 d6x0 d7x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (22) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 0 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 a (7) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 18 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 19 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 20 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d4x0 d11x0 d12x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d11x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 0 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d6x0 d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 3 h.q.he.2 high.eq d1x0 d2x0 d3x1 d5x3 d6x0 d8x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 10 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d13x0
              ·rcases step53 w (87) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 21 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d6x0 d10x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 1 h.q.he.2 high.w5 d1x0 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 22 ζ h.q.hc h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 23 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d4x0 d9x0 d10x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (23) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 w (90) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d10x0 d11x0
             ·rcases step53 k (54) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 25 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d12x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 26 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya lm high.eq d0x0 d1x0 d2x0 d3x1 d4x0
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 27 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d4x0 d5x2
       ·rcases step53 k (53) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 4 h.q.he.2 high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d4x0 d6x0
        ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d8x0|d8x0
          ·rcases step53 p (122) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 a (8) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 6 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d5x3 d9x0 d10x0 d11x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 2 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 0 h.q.hi ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d8x0 d9x0 d12x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (22) with d11x0|d11x0
             ·rcases step53 p (156) with d12x0|d12x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 7 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d10x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 10 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d13x0
              ·rcases step53 a (4) with d13x0|d13x0
               ·rcases step53 p (158) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 8 ζ h.q.hc h.q.he.2 h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d10x0 d13x0 d14x0
                ·rcases step53 w (87) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 28 ζ h.q.hc h.q.he.2 h.q.hi h.pay.pole.1 un ya hg high.eq d2x0 d4x0 d6x0 d10x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 11 h.q.he.2 high.eq high.w5 d1x0 d2x0 d3x1 d13x0 d15x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 10 h.q.he.2 hg high.eq high.w5 d2x0 d3x1 d11x0 d13x0
             ·rcases step53 p (126) with d12x0|d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 9 ζ h.q.hc h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d5x3 d7x0 d10x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 1 h.q.he.2 ay high.eq high.w5 d1x0 d2x0 d3x1 d5x3 d8x0 d12x0 d13x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 22 ζ h.q.hc h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x1 d7x0 d10x0 d11x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 23 ζ h.q.hc h.q.hi h.pay.pole.1 un ay high.eq high.w5 d1x0 d2x0 d7x0 d8x0 d10x0 d13x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
          ·rcases splitGap53 h.q.hp (by decide) (23) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d8x0 d9x0
           ·rcases step53 w (90) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 24 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya hg high.eq d0x0 d2x0 d3x1 d9x0 d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 1 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 25 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x1 d7x0 d11x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (158) with d9x0|d9x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 hg lm d2x0 d3x1 d4x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 4 h.q.he.2 high.eq d1x0 d2x0 d3x1 d5x3 d6x0 d7x0 d9x0 d10x0
           ·rcases step53 r (44) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 2 h.q.he.2 hg lm d2x0 d3x1 d4x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 29 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d7x0 d10x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f3 Bfrk2 0 h.q.hi d2x0 d3x1 d8x0
          ·rcases step53 p (119) with d9x0|d9x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (4) with d11x0|d11x0
             ·rcases step53 r (47) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 10 ζ h.q.hc h.q.he.2 h.pay.pole.1 un high.eq high.w5 d1x0 d2x0 d5x3 d6x0 d9x0 d10x0 d11x0 d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 2 h.q.he.2 ay high.eq d0x0 d1x0 d2x0 d3x1 d5x3 d9x0 d11x0 d12x0
             ·rcases splitGap53 h.q.hp (by decide) (23) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 3 h.q.he.2 ya hg high.eq high.w5 d2x0 d3x1 d11x0 d12x0
              ·rcases step53 k (54) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 12 h.q.he.2 high.w5 d0x0 d1x0 d2x0 d3x1 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 30 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d13x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
           ·rcases step53 b (0) with d10x0|d10x0
            ·rcases step53 k (54) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 31 ζ h.q.hc h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d7x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk13 30 ζ h.q.hc h.q.hi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d8x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d2x0 d3x1 d10x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 0 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 1 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 3 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 5 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 6 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 8 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 9 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 10 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 11 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 12 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 13 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 14 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 15 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 18 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 19 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 11 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 12 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 24 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
     ·rcases splitGap53 h.q.hp (by decide) (22) with d4x0|d4x0
      ·rcases step53 r (44) with d5x0|d5x0
       ·rcases high.step66 (0) h.q.hi h.q.he.1 h.pay.pole.1 with d6x0|d6x0|d6x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
         ·rcases step53 e (0) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 5 h.q.hv.1 hg ie high.eq d3x0 d3x1 d5x0 d6x0 d8x0
          ·rcases splitGap53 h.q.hp (by decide) (21) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 3 h.q.hv.1 h.q.hv.2 hg ie lm high.eq d3x1 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d5x0 d8x0 d9x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 4 h.q.hv.1 h.q.hv.2 ya hg ie lm d5x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 5 h.q.hv.1 ie lm high.eq d3x1 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 3 h.q.hv.1 h.q.hv.2 hg ie lm d5x0 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 0 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 6 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg high.eq high.w5 d4x0 d6x0
      ·rcases high.step66 (1) h.q.hi h.q.he.1 h.pay.pole.1 with d5x0|d5x0|d5x0
       ·rcases step53 r (46) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 1 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d4x0 d5x0 d6x0
        ·rcases step53 k (53) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d9x0|d9x0
           ·rcases step53 r (48) with d10x0|d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 2 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d6x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 3 ζ h.q.hc h.bi h.pay.pole.1 un high.w5 d1x0 d2x0 d3x2 d7x0 d9x0 d10x0 d11x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 4 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x2 d8x0 d9x0 d10x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 5 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases step53 r (50) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 6 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d8x0 d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d5x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 8 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d7x0 d10x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 0 h.q.he.1 high.eq d1x0 d3x1 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (23) with d6x0|d6x0
        ·rcases step53 p (374) with d7x0|d7x0
         ·rcases step53 w (89) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 1 h.q.hv.1 hg ie high.eq d0x0 d3x3 d5x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 4 h.q.he.2 h.q.hv.1 h.q.hv.2 high.w5 d1x0 d6x0 d8x0
         ·rcases step53 k (53) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 6 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d4x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 9 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d5x0 d6x0 d8x0
        ·rcases high.step66 (2) h.q.hi h.q.he.1 h.pay.pole.1 with d7x0|d7x0|d7x0
         ·rcases step53 r (48) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 10 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d6x0 d7x0 d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 11 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d7x0 d8x0 d9x0
           ·rcases step53 k (53) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 7 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d8x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 12 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d3x2 d9x0 d10x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 1 h.q.he.1 high.eq d1x0 d3x1 d6x0 d7x0
         ·rcases splitGap53 h.q.hp (by decide) (24) with d8x0|d8x0
          ·rcases step53 k (53) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 8 h.q.hv.1 h.q.hv.2 ie high.w5 d0x0 d1x0 d6x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 13 ζ h.q.hc h.bi h.pay.pole.1 un ya high.eq high.w5 d1x0 d2x0 d3x2 d7x0 d8x0 d9x0
          ·rcases high.step66 (3) h.q.hi h.q.he.1 h.pay.pole.1 with d9x0|d9x0|d9x0
           ·rcases step53 r (50) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 14 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d8x0 d9x0 d10x0
            ·rcases step53 e (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 7 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 15 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d10x0 d11x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 16 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d8x0 d9x0
           ·rcases splitGap53 h.q.hp (by decide) (25) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 17 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d9x0 d10x0
            ·rcases high.step66 (4) h.q.hi h.q.he.1 h.pay.pole.1 with d11x0|d11x0|d11x0
             ·rcases step53 r (52) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 18 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d10x0 d11x0 d12x0
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 19 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq d0x0 d1x0 d2x0 d11x0 d12x0 d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 20 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d12x0 d13x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 21 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d10x0 d11x0
             ·rcases step53 p (390) with d12x0|d12x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 11 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq d0x0 d1x0 d2x0 d3x3 d12x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 2 h.q.he.1 h.q.hv.1 ie high.eq d0x0 d1x0 d3x3 d12x0 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 12 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d3x3 d12x0 d15x0
              ·rcases step53 r (53) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 9 h.q.hv.1 h.q.hv.2 hg ie high.eq high.w5 d11x0 d13x0
               ·rcases high.step66 (5) h.q.hi h.q.he.1 h.pay.pole.1 with d14x0|d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (10) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 24 ζ h.q.hc h.bi h.pay.pole.1 un ay high.eq high.w5 d0x0 d1x0 d2x0 d13x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 22 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 25 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un ya high.eq d0x0 d1x0 d2x0 d3x2 d13x0 d14x0
                ·rcases step53 k (55) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 23 ζ h.q.hc h.bi h.pay.pole.1 un ya ie high.eq high.w5 d0x0 d1x0 d2x0 d14x0 d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w5 d0x0 d1x0 d2x0 d15x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 27 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ya high.eq high.w2 d0x0 d1x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 28 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 29 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya lm la high.eq high.w2 d1x0 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 30 ζ h.q.hi h.q.hv.1 h.bi h.so un ut ya cm lm la high.eq high.w2 d1x1
theorem planE64rangex66:EvenRules53 64 ⟨35060363,2529007,-30540468,8704920,6565914,-15270234,-8671810,1053123,2033175,13132240,0,5000000000,26858,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 2 ζ h.q.hc h.q.hv.1 h.bi h.so re yn ez ezr erz d0x0 d1x0
   ·rcases step53 r (0) with d2x0|d2x0
    ·rcases step53 k (-1) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 3 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hr h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 4 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 un yn ezr d0x0 d2x0 d3x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 5 ζ h.q.hc h.bi h.pay.pole.1 un ay ezr erz d0x0 d1x1 d2x0 d3x0
     ·rcases step53 e (0) with d4x0|d4x0
      ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 6 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay d0x0 d1x1 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 7 ζ h.q.hc h.q.hv.1 h.bi h.pay.pole.1 ut ay ez erz d0x0 d1x1 d3x0 d4x0
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 8 ζ h.q.hc h.q.hv.1 h.bi h.so h.pay.pole.1 ut ay ez d0x0 d1x1 d1x2 d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 2 h.q.he.2 d0x0 d1x1 d1x2 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 9 ζ h.q.hc h.bi h.pay.pole.1 ut ay az d0x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 10 ζ h.q.hc h.q.he.2 h.bi h.so h.pay.pole.1 ut ez d0x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 11 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 yn kz d3x0 d3x5 ve vr vw
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 12 ζ h.q.hc h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi un ut yn ay erz az d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f12 Bfrk10 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.bi h.so un ut yn ez kwz d0x0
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
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk14 31 ζ h.q.hc h.q.he.2 h.q.hv.2 h.q.hK h.bi h.so un ut yn hg d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 5 h.q.hv.1 h.q.hs re ie d3x0 d4x0 d5x0
      ·rcases step53 b (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 0 ζ h.q.hc h.q.hi h.so un ut ue yn hg hw d1x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 1 ζ h.q.hc h.bi re un ut yn hg ie d1x0 d3x0 d4x0 d5x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 13 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 2 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.bi h.so un ut yn hg ie d2x0 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 3 h.q.hv.1 h.q.hv.2 hw d0x0 d2x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·rcases step53 w (-1) with d3x0|d3x0
     ·rcases step53 k (1) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 3 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x3 d1x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d1x0 d1x2 d1x5 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 1 h.q.he.2 d1x3 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 5 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 yn hg ie d0x0 d1x0 d1x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 4 h.q.hv.2 hw d0x0 d1x0 d2x0
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d0x0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d1x0 d2x0
   ·rcases step53 k (3) with d2x0|d2x0
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d0x0 d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pole.1 yn hg d0x0 d3x0 d3x3 d3x5 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk4 5 h.q.hv.2 hw d2x0 d3x0 d4x0
    ·rcases splitGap53 h.q.hp (by decide) (1) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi un ut uv yn hg d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 11 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d3x0 d4x0
     ·rcases step53 k (4) with d4x0|d4x0
      ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 12 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so un ut yn hg hw d2x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 13 ζ h.q.hc h.q.hi h.bi h.pay.pole.1 yn hg ie d3x0 d4x0 d5x0 d5x3 d5x5
      ·rcases splitGap53 h.q.hp (by decide) (2) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi un ut uv yn hg hw d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 15 ζ h.q.hc h.q.hv.2 h.bi h.so un ut uv yn hg ie hw d5x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 16 ζ h.q.hv.2 h.bi h.so av yn cm hg ie lm la high.eq d0x0 d1x0
   ·rcases splitMultiple53 hb0 (by decide) (2) with d2x0|d2x0
    ·rcases step53 w (77) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 17 ζ h.q.hv.2 h.bi h.pay.pole.1 ut yn cm hg ie la high.eq d0x0 d2x0 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (25) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 14 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 18 ζ h.q.hc h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq d0x0 d2x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 19 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut yn ie la hw high.eq d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hw high.eq d2x0 d4x0
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (20) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 20 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut yn high.eq d0x0 d1x1 d1x2 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 21 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay la high.eq d0x0 d1x1 d3x0 d3x1
     ·rcases splitGap53 h.q.hp (by decide) (63) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 7 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm d3x0 d4x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·rcases step53 r (128) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 22 ζ h.q.hv.1 h.bi h.pay.pole.1 ut yn ie lm la high.w2 d3x0 d3x1 d4x0 d6x0
        ·rcases splitMultiple53 hb0 (by decide) (7) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 23 ζ h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn ie la high.eq d3x0 d3x1 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 24 ζ h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d3x1 d5x0 d6x0 d7x0
       ·rcases step53 k (127) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 25 ζ h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya high.eq d3x0 d3x1 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 26 ζ h.bi h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d1x2 d3x0 d3x1 d5x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 27 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut yn cm la high.eq d0x0 d1x1 d3x1
   ·rcases step53 b (0) with d2x0|d2x0
    ·rcases step53 w (85) with d3x0|d3x0
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 5 h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so hg high.eq d1x2 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 28 ζ h.q.he.2 h.q.hi h.q.ha h.pay.pole.1 ut yn cm hg high.eq d0x0 d2x0 d3x0 d4x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d1x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 15 h.q.he.2 lm high.eq d0x0 d1x1 d3x0 d4x0 d5x0
       ·rcases splitMultiple53 hb0 (by decide) (2) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d2x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 30 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d2x0 d3x0 d4x0 d5x2 d6x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 4 ay d5x1 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk5 8 h.q.he.2 hg lm d0x0 d1x1 d5x1 d7x0
         ·rcases step53 k (43) with d8x0|d8x0
          ·rcases splitMultiple53 hb0 (by decide) (2) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 6 h.q.he.2 h.q.hv.1 h.b0 h.so hg high.eq d1x1 d1x2 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 16 h.q.hv.1 h.q.hv.2 high.w5 d1x1 d4x0 d7x0 d8x0 d9x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d9x0|d9x0
           ·rcases splitMultiple53 hb0 (by decide) (2) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 7 h.q.he.2 h.q.hi h.b0 h.so ay d1x2 d3x0 d8x0 d9x0 d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 31 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq d0x0 d1x1 d2x0 d4x0 d7x0 d9x0 d10x0
           ·rcases splitGap53 h.q.hp (by decide) (22) with d10x0|d10x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 2 h.q.he.2 d3x0 d8x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 0 ζ h.q.hc h.q.hi h.pay.pole.1 ut ya high.eq high.w5 d0x0 d2x0 d4x0 d9x0 d10x0 d11x0
            ·rcases splitMultiple53 hb0 (by decide) (2) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk15 29 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.pay.pole.1 ut ay hg high.eq d1x2 d2x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 1 ζ h.q.hc h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d1x1 d2x0 d4x0 d10x0 d11x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 2 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 3 ζ h.q.hi h.so h.pay.pole.1 ut yn lm la high.eq d0x0 d1x1 d2x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 4 ζ h.q.hi h.so h.pay.pole.1 ut yn cm lm la high.eq d0x0 d1x1 d2x0 d4x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f4 Bfrk3 0 h.q.he.2 h.bi d0x0 d1x1 d2x0
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 7 h.q.hv.1 ay ie lm high.eq d1x1 d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 5 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d2x0 d5x0
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 18 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 w (88) with d7x0|d7x0
         ·rcases step53 p (375) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 8 h.q.hv.1 ie lm high.eq high.w5 d1x3 d3x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 9 h.q.hv.1 ie high.eq d1x3 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 6 ζ h.q.hc h.bi h.pay.pole.1 ut ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0 d9x0
           ·rcases step53 p (377) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 13 ζ h.q.hc h.q.hv.1 h.pay.pole.1 ut ay ie high.eq high.w5 d1x3 d3x0 d4x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 3 h.q.hv.1 h.bi ie high.eq d1x3 d4x0 d6x0 d7x0 d9x0 d10x0 d11x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 7 ζ h.q.hc h.q.he.1 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d3x0 d4x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d4x0 d7x0 d9x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 10 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d4x0 d4x1
      ·rcases step53 w (257) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 11 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·rcases step53 r (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 19 h.q.hv.1 h.q.hv.2 ie lm high.eq d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (64) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 h.q.he.2 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 12 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d4x1 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d0x0 d2x0 d4x1
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk7 7 h.q.hv.1 ay ie lm high.eq d1x1 d2x0
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 5 ζ h.q.hv.1 h.q.hv.2 h.so h.pay.pole.1 ut ay cm hg ie hw high.eq d1x1 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (21) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 17 h.q.he.2 h.q.hv.1 h.q.hv.2 ya hg lm d2x0 d5x0
       ·rcases step53 k (52) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 18 h.q.hv.1 h.q.hv.2 ie high.w5 d3x0 d4x0 d5x0 d6x0
        ·rcases step53 w (88) with d7x0|d7x0
         ·rcases step53 p (375) with d8x0|d8x0
          ·rcases step53 e (0) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 8 h.q.hv.1 ie lm high.eq high.w5 d1x3 d3x0 d4x0 d8x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk8 9 h.q.hv.1 ie high.eq d1x3 d4x0 d5x0 d6x0 d7x0 d8x0 d9x0
          ·rcases step53 r (44) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 6 ζ h.q.hc h.bi h.pay.pole.1 ut ie lm high.eq d0x0 d2x0 d3x0 d4x0 d5x0 d9x0
           ·rcases step53 p (377) with d10x0|d10x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk17 13 ζ h.q.hc h.q.hv.1 h.pay.pole.1 ut ay ie high.eq high.w5 d1x3 d3x0 d4x0 d9x0 d10x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f10 Bfrk9 3 h.q.hv.1 h.bi ie high.eq d1x3 d4x0 d6x0 d7x0 d9x0 d10x0 d11x0
            ·rcases step53 b (0) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 7 ζ h.q.hc h.q.he.1 h.q.hi h.pay.pole.1 ut ay high.eq high.w5 d0x0 d3x0 d4x0 d9x0 d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 8 ζ h.q.hc h.q.he.2 h.bi h.pay.pole.1 ut ay high.eq d0x0 d3x0 d4x0 d7x0 d9x0 d11x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 9 ζ h.q.hc h.q.hv.2 h.bi h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d6x0 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 10 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya lm high.eq d0x0 d2x0 d4x0 d4x1
      ·rcases step53 w (257) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 11 ζ h.bi h.so h.pay.pole.1 ut ya ie high.eq d0x0 d1x1 d2x0 d4x0 d4x1 d5x0
       ·rcases step53 r (129) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 19 h.q.hv.1 h.q.hv.2 ie lm high.eq d4x0 d5x0 d6x0
        ·rcases splitGap53 h.q.hp (by decide) (64) with d7x0|d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 5 h.q.he.2 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 12 ζ h.q.hv.2 h.bi h.so h.pay.pole.1 ut ay ie high.eq high.w5 d0x0 d4x0 d4x1 d7x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 ut ya cm lm high.eq d0x0 d2x0 d4x1
  ·rcases splitMultiple53 hb0 (by decide) (2) with d1x0|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 14 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm hg high.eq d0x0 d0x1 d0x5 d1x0
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 15 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 16 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn high.eq high.w2 d0x0 d0x1 d0x5 d2x0 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (64) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk6 20 h.q.he.2 h.q.hv.2 high.eq high.w2 d0x0 d0x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 17 ζ h.q.hi h.bi h.so h.pay.pole.1 yn ie high.eq d0x0 d0x1 d0x5 d2x0 d2x1 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 Bfrk16 18 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.pay.pole.1 yn cm high.eq high.w2 d0x0 d0x1 d0x5 d2x1
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsBranchE64Cert0x66
