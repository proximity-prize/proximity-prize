import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option Elab.async false

set_option linter.all false

section UnitAffineLocal8x68
section
set_option linter.all false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6800
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr2:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr3:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr10:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr11:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr12:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr13:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2145700782 (.sub (.v 0) (.v 1))) (.mul 1851418987 (.v 1))) (.mul (-1743609316) (.v 2))) (.mul 649794923 (.v 3))) (.mul 788927103 (.sub (.v 4) (.v 5)))) (.mul (-1345825938) (.v 6))) (.mul (-857452777) (.sub (.v 7) (.v 5)))) (.mul 11046815 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 276199528 (.v 11))) (.mul 24544047 (.v 12))) (.mul 12968664 (.v 10))) (.k 0)
private noncomputable def fr14:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr17:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr18:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr20:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr21:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr22:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr23:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr24:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr25:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr27:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 1))
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr29:FQ.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fr30:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr31:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fr32:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fr33:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.k 128) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr36:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-128))
private noncomputable def fr37:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr38:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr39:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr40:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr41:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 2145700782 (.sub (.v 0) (.v 1))) (.mul 1851418987 (.v 1))) (.mul (-1743609316) (.v 2))) (.mul 649794923 (.v 3))) (.mul 788927103 (.sub (.v 4) (.v 5)))) (.mul (-1345825938) (.v 6))) (.mul (-857452777) (.sub (.v 7) (.v 5)))) (.mul 11046815 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 276199528 (.v 11))) (.mul 2101297888 (.v 6))) (.mul 24544047 (.v 12))) (.mul 12968664 (.v 10))) (.mul 6000 (.v 13))) (.k 0)
private noncomputable def fr42:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr43:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr45:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 128 (.k 2))
private noncomputable def fr47:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 50))
private noncomputable def fr48:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr49:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr50:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr51:FQ.R:=.le (.v 4) (.k 102)
private noncomputable def fr52:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.k 2))
private noncomputable def fr54:FQ.R:=.le (.sub (.v 13) (.k 128)) (.v 11)
private noncomputable def fr55:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 51))
private noncomputable def fr56:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 13)) (.v 8)) (.v 4))
private noncomputable def fr57:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr58:FQ.R:=.le (.v 7) (.k 154)
private noncomputable def fr59:FQ.R:=.le (.add (.k 154) (.k 1)) (.v 7)
private noncomputable def fr60:FQ.R:=.le (.v 3) (.k 77)
private noncomputable def fr61:FQ.R:=.le (.add (.k 77) (.k 1)) (.v 3)
private noncomputable def fr62:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr63:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr64:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def fr65:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 10)) (.v 7)) (.v 3))
private noncomputable def fr66:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 10)))) (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 5))
private noncomputable def fr67:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr68:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr69:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 7)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr70:FQ.R:=.le (.sub (.v 3) (.v 5)) (.mul 2 (.k 43))
private noncomputable def fr71:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 42))
private noncomputable def fr72:FQ.R:=.le (.v 9) (.k 146)
private noncomputable def fr73:FQ.R:=.eq (.v 13) (.k 128)
private noncomputable def fr74:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 13)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr75:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr76:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 12)
private noncomputable def fr77:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 42))
private noncomputable def fr78:FQ.R:=.le (.v 3) (.k 106)
private noncomputable def fr79:FQ.R:=.le (.add (.k 106) (.k 1)) (.v 3)
private noncomputable def fr80:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 43))
private noncomputable def fr81:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr82:FQ.R:=.le (.v 10) (.k 173)
private noncomputable def fr83:FQ.R:=.le (.v 7) (.k 171)
private noncomputable def fr84:FQ.R:=.le (.add (.k 171) (.k 1)) (.v 7)
private noncomputable def fr85:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr86:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 10)
private noncomputable def fr87:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr88:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 43))
private noncomputable def fr89:FQ.R:=.le (.mul 4 (.add (.k 43) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr91:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def fr92:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr93:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr96:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr97:FQ.R:=.le (.v 2) (.k 106)
private noncomputable def fr98:FQ.R:=.le (.v 10) (.k 168)
private noncomputable def fr99:FQ.R:=.le (.v 7) (.k 173)
private noncomputable def fr100:FQ.R:=.le (.add (.k 173) (.k 1)) (.v 7)
private noncomputable def fr101:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr102:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr103:FQ.R:=.le (.add (.k 168) (.k 1)) (.v 1)
private noncomputable def fr104:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 42))
private noncomputable def fr105:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr106:FQ.R:=.le (.v 12) (.k 132)
private noncomputable def fr107:FQ.R:=.le (.v 8) (.k 5)
private noncomputable def fr108:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 0)
private noncomputable def fr109:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 2))
private noncomputable def fr110:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr111:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr112:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 5)
private noncomputable def fr113:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr114:FQ.R:=.le (.k 128) (.v 6)
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.add (.k 43) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr116:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr117:FQ.R:=.le (.v 2) (.k 88)
private noncomputable def fr118:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 4)
private noncomputable def fr119:FQ.R:=.le (.mul 4 (.add (.k 42) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr120:FQ.R:=.le (.v 12) (.k 134)
private noncomputable def fr121:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 8)
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr123:FQ.R:=.le (.add (.k 132) (.k 1)) (.v 12)
private noncomputable def fr124:FQ.R:=.le (.add (.k 134) (.k 1)) (.v 12)
private noncomputable def fr125:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr126:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr127:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr128:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr129:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr130:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr131:FQ.R:=.le (.k 2) (.v 8)
private noncomputable def fr132:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr133:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fr134:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr135:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 45))
private noncomputable def fr136:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 3))
private noncomputable def fr137:FQ.R:=.eq (.v 8) (.k 128)
private noncomputable def fr138:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.add (.k 45) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr140:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 5))
private noncomputable def fr141:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr142:FQ.R:=.le (.v 2) (.k 108)
private noncomputable def fr143:FQ.R:=.le (.v 6) (.add (.k 1) (.sub (.v 6) (.v 7)))
private noncomputable def fr144:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 7)) (.v 5)) (.v 2))
private noncomputable def fr145:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr146:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr148:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr149:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 45))
private noncomputable def fr150:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def fr151:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr152:FQ.R:=.le (.mul 2 (.add (.k 45) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr153:FQ.R:=.le (.v 2) (.k 92)
private noncomputable def fr154:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr155:FQ.R:=.eq (.v 4) (.k 128)
private noncomputable def fr156:FQ.R:=.le (.add (.k 92) (.k 1)) (.v 1)
private noncomputable def fr157:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr158:FQ.R:=.le (.v 0) (.k 108)
private noncomputable def fr159:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def fr160:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 0)
private noncomputable def fr161:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 6))
private noncomputable def fr162:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr164:FQ.R:=.le (.mul 2 (.add (.k 6) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr165:FQ.R:=.le (.v 4) (.k 93)
private noncomputable def fr166:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr167:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr168:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 3)) (.v 1))
private noncomputable def fr169:FQ.R:=.eq (.v 5) (.k 128)
private noncomputable def fr170:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 1)
private noncomputable def fr171:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr172:FQ.R:=.le (.v 3) (.add (.k 1) (.sub (.v 3) (.v 4)))
private noncomputable def fr173:FQ.R:=.le (.add (.k 93) (.k 1)) (.v 0)
private noncomputable def fr174:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 46))
private noncomputable def fr175:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 46) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr177:FQ.R:=.le (.v 2) (.k 94)
private noncomputable def fr178:FQ.R:=.le (.add (.k 94) (.k 1)) (.v 3)
private noncomputable def fr179:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.add (.k 108) (.k 1)) (.v 3)
private noncomputable def fr181:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 47))
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.add (.k 47) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr183:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 9))
private noncomputable def fr184:FQ.R:=.le (.v 2) (.k 109)
private noncomputable def fr185:FQ.R:=.le (.mul 2 (.add (.k 9) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr186:FQ.R:=.le (.v 2) (.k 96)
private noncomputable def fr187:FQ.R:=.le (.add (.k 96) (.k 1)) (.v 1)
private noncomputable def fr188:FQ.R:=.le (.v 0) (.k 109)
private noncomputable def fr189:FQ.R:=.le (.v 3) (.k 20)
private noncomputable def fr190:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr191:FQ.R:=.eq (.v 7) (.k 128)
private noncomputable def fr192:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 6)
private noncomputable def fr193:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 7)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr194:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 48))
private noncomputable def fr195:FQ.R:=.le (.v 12) (.k 244)
private noncomputable def fr196:FQ.R:=.le (.add (.k 20) (.k 1)) (.v 8)
private noncomputable def fr197:FQ.R:=.le (.add (.k 244) (.k 1)) (.v 12)
private noncomputable def fr198:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 8)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr199:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 6)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 6))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 7))
private noncomputable def fr200:FQ.R:=.le (.v 7) (.k 208)
private noncomputable def fr201:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr202:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr203:FQ.R:=.le (.mul 2 (.add (.k 48) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr204:FQ.R:=.le (.add (.k 109) (.k 1)) (.v 3)
private noncomputable def fr205:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 13))
private noncomputable def fr206:FQ.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr207:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr208:FQ.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 50))
private noncomputable def fr210:FQ.R:=.le (.v 7) (.k 183)
private noncomputable def fr211:FQ.R:=.le (.add (.k 183) (.k 1)) (.v 4)
private noncomputable def fr212:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 5)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr213:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 50))
private noncomputable def fr214:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr215:FQ.R:=.le (.sub (.v 6) (.v 7)) (.mul 2 (.k 14))
private noncomputable def fr216:FQ.R:=.le (.v 2) (.k 110)
private noncomputable def fr217:FQ.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr218:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr219:FQ.R:=.le (.v 2) (.k 102)
private noncomputable def fr220:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 1)
private noncomputable def fr221:FQ.R:=.le (.v 0) (.k 110)
private noncomputable def fr222:FQ.R:=.le (.v 3) (.k 31)
private noncomputable def fr223:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 0)
private noncomputable def fr224:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 15))
private noncomputable def fr225:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr226:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 5)
private noncomputable def fr227:FQ.R:=.le (.mul 128 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr228:FQ.R:=.le (.v 1) (.k 110)
private noncomputable def fr229:FQ.R:=.le (.add (.k 103) (.k 1)) (.v 1)
private noncomputable def fr230:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 16))
private noncomputable def fr231:FQ.R:=.le (.add (.k 103) (.k 1)) (.v 0)
private noncomputable def fr232:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 51))
private noncomputable def fr233:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr234:FQ.R:=.le (.v 2) (.k 104)
private noncomputable def fr235:FQ.R:=.le (.add (.k 104) (.k 1)) (.v 1)
private noncomputable def fr236:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 17))
private noncomputable def fr237:FQ.R:=.le (.add (.k 110) (.k 1)) (.v 3)
private noncomputable def fr238:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 17))
private noncomputable def fr239:FQ.R:=.le (.v 12) (.k 152)
private noncomputable def fr240:FQ.R:=.le (.v 4) (.k 104)
private noncomputable def fr241:FQ.R:=.le (.add (.k 104) (.k 1)) (.v 4)
private noncomputable def fr242:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr243:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def fr244:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 52))
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.add (.k 52) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr246:FQ.R:=.le (.v 8) (.k 38)
private noncomputable def fr247:FQ.R:=.le (.v 12) (.k 141)
private noncomputable def fr248:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 12)
private noncomputable def fr249:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 8)
private noncomputable def fr250:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr251:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr252:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr253:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fr255:FQ.R:=.eq (.v 11) (.v 13)
private noncomputable def fr256:FQ.R:=.eq (.v 13) (.mul 2 (.k 128))
private noncomputable def fr257:FQ.R:=.eq (.v 13) (.mul 3 (.k 128))
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 11))
private noncomputable def fr259:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr260:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr261:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr262:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr263:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr264:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr265:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr266:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 20000009500 (.sub (.v 0) (.v 1))) (.mul 20000003000 (.v 1))) (.mul (-6727095494) (.v 2))) (.mul 4423509955 (.v 3))) (.mul 9241774152 (.sub (.v 4) (.v 5)))) (.mul (-5279556026) (.v 6))) (.mul (-3138024102) (.sub (.v 7) (.v 5)))) (.mul 1319889007 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 977784751 (.v 11))) (.mul 401241595 (.v 12))) (.mul 6000 (.v 10))) (.mul 2362799398 (.v 13))) (.mul 595444844 (.v 14))) (.mul 479433559 (.v 15))) (.k 0)
private noncomputable def fr267:FQ.R:=.le (.k 16) (.v 13)
private noncomputable def fr268:FQ.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def fr269:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr270:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def fr271:FQ.R:=.le (.k (-16)) (.v 14)
private noncomputable def fr272:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr273:FQ.R:=.le (.mul (-3) (.k 16)) (.v 15)
private noncomputable def fr274:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr275:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr276:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr277:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr278:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr279:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr280:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr281:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 8)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr282:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 8)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 8)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr283:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr284:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.v 8) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr285:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr286:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fr287:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr288:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 12))
private noncomputable def fr289:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr290:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fr291:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 8)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr292:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 12)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 8)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr293:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr294:FQ.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def fr295:FQ.R:=.le (.mul 2 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr296:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 8))) (.k 2)) (.mul 3 (.add (.add (.v 12) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr297:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-16))
private noncomputable def fr298:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr299:FQ.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def fr300:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr301:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr302:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr303:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 16))
private noncomputable def fr304:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def fr305:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr306:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr307:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 16))
private noncomputable def fr308:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr309:FQ.R:=.le (.k (-16)) (.v 15)
private noncomputable def fr310:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr311:FQ.R:=.le (.sub (.v 13) (.k 16)) (.v 11)
private noncomputable def fr312:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 20000009500 (.sub (.v 0) (.v 1))) (.mul 20000003000 (.v 1))) (.mul (-6727095494) (.v 2))) (.mul 4423509955 (.v 3))) (.mul 9241774152 (.sub (.v 4) (.v 5)))) (.mul (-5279556026) (.v 6))) (.mul (-3138024102) (.sub (.v 7) (.v 5)))) (.mul 1319889007 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 977784751 (.v 11))) (.mul 5000 (.v 6))) (.mul 401241595 (.v 12))) (.mul 6000 (.v 10))) (.mul (-5258374730) (.v 13))) (.mul 2362799398 (.v 14))) (.mul 595444844 (.v 15))) (.mul 479433559 (.v 16))) (.k 0)
private noncomputable def fr313:FQ.R:=.le (.add (.mul 2 (.v 13)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr314:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr315:FQ.R:=.le (.mul (-6) (.k 16)) (.v 16)
private noncomputable def fr316:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr317:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr318:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr319:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr320:FQ.R:=.le (.v 13) (.v 4)
private noncomputable def fr321:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr322:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr323:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr324:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr325:FQ.R:=.le (.mul (-4) (.k 16)) (.v 16)
private noncomputable def fr326:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr327:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 13))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr328:FQ.R:=.le (.v 17) (.k 16)
private noncomputable def fr329:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr330:FQ.R:=.le (.mul 1 (.k 16)) (.v 16)
private noncomputable def fr331:FQ.R:=.le (.mul 2 (.k 16)) (.v 15)
private noncomputable def fr332:FQ.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def fr333:FQ.R:=.le (.mul 6 (.k 16)) (.v 16)
private noncomputable def fr334:FQ.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def fr335:FQ.R:=.eq (.v 13) (.k 16)
private noncomputable def fr336:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr337:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr338:FQ.R:=.le (.mul 4 (.k 16)) (.v 15)
private noncomputable def fr339:FQ.R:=.le (.add (.mul (-2) (.k 16)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr340:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr341:FQ.R:=.le (.sub (.v 17) (.k 16)) (.v 15)
private noncomputable def fr342:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 16))
private noncomputable def fr343:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr344:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr345:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr346:FQ.R:=.le (.k 16) (.v 7)
private noncomputable def fr347:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 16))
private noncomputable def fr348:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr349:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr350:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr351:FQ.R:=.le (.mul (-3) (.k 16)) (.v 16)
private noncomputable def fr352:FQ.R:=.le (.v 4) (.k 14)
private noncomputable def fr353:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fr354:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr355:FQ.R:=.le (.mul (-2) (.k 16)) (.v 16)
private noncomputable def fr356:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 16))
private noncomputable def fr357:FQ.R:=.le (.v 4) (.k 11)
private noncomputable def fr358:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr359:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr360:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr361:FQ.R:=.le (.mul 0 (.k 16)) (.v 16)
private noncomputable def fr362:FQ.R:=.le (.v 7) (.k 21)
private noncomputable def fr363:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 5)
private noncomputable def fr364:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 0)
private noncomputable def fr365:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 5))
private noncomputable def fr366:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 4)
private noncomputable def fr367:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr368:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr369:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr370:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr371:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr372:FQ.R:=.le (.v 4) (.k 12)
private noncomputable def fr373:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def fr374:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr375:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr376:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr377:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr378:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr379:FQ.R:=.eq (.v 13) (.mul 2 (.k 16))
private noncomputable def fr380:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 16))
private noncomputable def fr381:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 16))
private noncomputable def fr382:FQ.R:=.le (.mul 11 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr383:FQ.R:=.le (.v 4) (.k 21)
private noncomputable def fr384:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def fr385:FQ.R:=.eq (.v 13) (.mul 3 (.k 16))
private noncomputable def fr386:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 16))
private noncomputable def fr387:FQ.R:=.eq (.v 5) (.mul 3 (.k 16))
private noncomputable def fr388:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr389:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 15))
private noncomputable def fr390:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 16))
private noncomputable def fr391:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr392:FQ.R:=.le (.mul 17 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr393:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def fr394:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1714412510 (.sub (.v 0) (.v 1))) (.mul 1583548609 (.v 1))) (.mul (-3339644586) (.v 2))) (.mul 720463233 (.v 3))) (.mul 949376561 (.sub (.v 4) (.v 5)))) (.mul (-1669823793) (.v 6))) (.mul (-993948078) (.sub (.v 7) (.v 5)))) (.mul 33550609 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 318072363 (.v 11))) (.mul 27592211 (.v 12))) (.mul 6000 (.v 10))) (.k 0)
private noncomputable def fr395:FQ.R:=.le (.v 3) (.k (-1))
private noncomputable def fr396:FQ.R:=.le (.add (.k (-1)) (.k 1)) (.v 3)
private noncomputable def fr397:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr398:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr399:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fr400:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr401:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr402:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr403:FQ.R:=.eq (.add (.sub (.v 0) (.v 1)) (.v 3)) (.k 0)
private noncomputable def fr404:FQ.R:=.le (.add (.sub (.v 4) (.mul 2 (.v 3))) (.k 1)) (.v 0)
private noncomputable def fr405:FQ.R:=.le (.add (.v 1) (.mul 2 (.v 3))) (.mul 2 (.v 4))
private noncomputable def fr406:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 0))
private noncomputable def fr407:FQ.R:=.le (.k 1024) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr408:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k (-1024))
private noncomputable def fr409:FQ.R:=.le (.k 1024) (.v 13)
private noncomputable def fr410:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr411:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1714412510 (.sub (.v 0) (.v 1))) (.mul 1583548609 (.v 1))) (.mul (-3339644586) (.v 2))) (.mul 720463233 (.v 3))) (.mul 949376561 (.sub (.v 4) (.v 5)))) (.mul (-1669823793) (.v 6))) (.mul (-993948078) (.sub (.v 7) (.v 5)))) (.mul 33550609 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 318072363 (.v 11))) (.mul 2531130729 (.v 6))) (.mul 27592211 (.v 12))) (.mul 6000 (.v 10))) (.mul 6000 (.v 13))) (.k 0)
private noncomputable def fr412:FQ.R:=.le (.k 1) (.v 4)
private noncomputable def fr413:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1024 (.k 0))
private noncomputable def fr414:FQ.R:=.le (.mul 1024 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 4)))
private noncomputable def fr415:FQ.R:=.le (.v 2) (.k 2)
private noncomputable def fr416:FQ.R:=.le (.v 4) (.add (.v 3) (.v 0))
private noncomputable def fr417:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr418:FQ.R:=.le (.mul 1024 (.add (.k 0) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr419:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 12) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr420:FQ.R:=.le (.v 3) (.k 3)
private noncomputable def fr421:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fr422:FQ.R:=.le (.k 1024) (.v 5)
private noncomputable def fr423:FQ.R:=.le (.v 2) (.k 682)
private noncomputable def fr424:FQ.R:=.le (.k 1024) (.v 8)
private noncomputable def fr425:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 1024 (.k 2))
private noncomputable def fr426:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 341))
private noncomputable def fr427:FQ.R:=.eq (.v 13) (.k 1024)
private noncomputable def fr428:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def fr429:FQ.R:=.le (.mul 1024 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr430:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 341))
private noncomputable def fr431:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr432:FQ.R:=.le (.k 1024) (.v 6)
private noncomputable def fr433:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr434:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 341))
private noncomputable def fr435:FQ.R:=.eq (.v 5) (.mul 2 (.k 1024))
private noncomputable def fr436:FQ.R:=.eq (.v 5) (.mul 3 (.k 1024))
private noncomputable def fr437:FQ.R:=.le (.mul 4 (.k 1024)) (.v 5)
private noncomputable def fr438:FQ.R:=.le (.v 3) (.k 613)
private noncomputable def fr439:FQ.R:=.le (.add (.k 613) (.k 1)) (.v 3)
private noncomputable def fr440:FQ.R:=.le (.mul 2 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1024 (.k 2))
private noncomputable def fr441:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 409))
private noncomputable def fr442:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr443:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr444:FQ.R:=.le (.mul 2 (.add (.k 409) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr445:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr446:FQ.R:=.le (.v 3) (.k 614)
private noncomputable def fr447:FQ.R:=.le (.add (.k 614) (.k 1)) (.v 3)
private noncomputable def fr448:FQ.R:=.le (.k 2) (.v 7)
private noncomputable def fr449:FQ.R:=.le (.mul 2 (.add (.k 409) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr450:FQ.R:=.le (.v 4) (.k 820)
private noncomputable def fr451:FQ.R:=.le (.add (.k 820) (.k 1)) (.v 4)
private noncomputable def fr452:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr453:FQ.R:=.eq (.v 6) (.k 1024)
private noncomputable def fr454:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr455:FQ.R:=.eq (.v 8) (.k 1024)
private noncomputable def fr456:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 8)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr457:FQ.R:=.le (.mul 1024 (.add (.k 2) (.k 1))) (.mul 2 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr458:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr459:FQ.R:=.le (.v 2) (.k 853)
private noncomputable def fr460:FQ.R:=.le (.add (.k 853) (.k 1)) (.v 3)
private noncomputable def fr461:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 342))
private noncomputable def fr462:FQ.R:=.le (.mul 2 (.add (.k 342) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr463:FQ.R:=.le (.v 2) (.k 686)
private noncomputable def fr464:FQ.R:=.le (.add (.k 686) (.k 1)) (.v 4)
private noncomputable def fr465:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 3))
private noncomputable def fr466:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 4)) (.v 1))
private noncomputable def fr467:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr468:FQ.R:=.le (.mul 5 (.v 3)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 1))) (.mul 2 (.v 2))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr469:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 343))
private noncomputable def fr470:FQ.R:=.le (.sub (.v 4) (.v 5)) (.v 4)
private noncomputable def fr471:FQ.R:=.le (.mul 2 (.add (.k 343) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr472:FQ.R:=.le (.v 2) (.k 854)
private noncomputable def fr473:FQ.R:=.le (.add (.k 854) (.k 1)) (.v 3)
private noncomputable def fr474:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 6))
private noncomputable def fr475:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 345))
private noncomputable def fr476:FQ.R:=.le (.v 7) (.k 1371)
private noncomputable def fr477:FQ.R:=.le (.add (.k 1371) (.k 1)) (.v 4)
private noncomputable def fr478:FQ.R:=.le (.v 5) (.k 14)
private noncomputable def fr479:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 8)
private noncomputable def fr480:FQ.R:=.le (.mul 2 (.add (.k 345) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr481:FQ.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 8))
private noncomputable def fr482:FQ.R:=.le (.mul 2 (.add (.k 8) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fr483:FQ.R:=.le (.add (.k 3248) (.k 1)) (.v 12)
private noncomputable def fr484:FQ.R:=.eq (.v 13) (.mul 2 (.k 1024))
private noncomputable def fr485:FQ.R:=.eq (.v 13) (.mul 3 (.k 1024))
private noncomputable def fr486:FQ.R:=.le (.mul 4 (.k 1024)) (.v 11)
private noncomputable def fr487:FQ.R:=.le (.sub (.v 13) (.k 1024)) (.v 11)
private noncomputable def fr488:FQ.R:=.le (.v 7) (.k 1228)
private noncomputable def fr489:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr490:FQ.R:=.eq (.v 4) (.k 1024)
private noncomputable def fr491:FQ.R:=.le (.add (.k 1228) (.k 1)) (.v 2)
private noncomputable def fr492:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr493:FQ.R:=.le (.mul 2 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 1024 (.k 2))
@[reducible] private noncomputable def frc1000:List FQ.C:=[⟨[fr62,fr63],[1,1]⟩]
private theorem frk1000:FQ.allOk 1 frc1000=true:=by decide +kernel
@[reducible] private noncomputable def frc2000:List FQ.C:=[⟨[fr103,fr104,fr63],[1,1,2]⟩,⟨[fr108,fr109,fr110],[1,1,1]⟩,⟨[fr160,fr161,fr110],[1,1,1]⟩,⟨[fr173,fr174,fr175],[1,1,1]⟩,⟨[fr223,fr224,fr110],[1,1,1]⟩,⟨[fr231,fr232,fr175],[1,1,1]⟩,⟨[fr364,fr365,fr175],[1,1,1]⟩,⟨[fr62,fr370,fr110],[1,1,1]⟩,⟨[fr442,fr443,fr63],[1,1,2]⟩]
private theorem frk2000:FQ.allOk 2 frc2000=true:=by decide +kernel
@[reducible] private noncomputable def frc3000:List FQ.C:=[⟨[fr4,fr162,fr141,fr81],[2,1,1,3]⟩,⟨[fr201,fr162,fr141,fr202],[2,1,1,3]⟩]
private theorem frk3000:FQ.allOk 3 frc3000=true:=by decide +kernel
@[reducible] private noncomputable def frc4000:List FQ.C:=[⟨[fr4,fr146,fr152,fr141,fr153],[2,1,3,1,3]⟩,⟨[fr166,fr167,fr11,fr81,fr151],[2,1,2,1,3]⟩,⟨[fr4,fr146,fr176,fr141,fr177],[2,1,3,1,3]⟩,⟨[fr4,fr146,fr218,fr141,fr219],[2,1,3,1,3]⟩,⟨[fr4,fr146,fr233,fr141,fr234],[2,1,3,1,3]⟩,⟨[fr4,fr146,fr462,fr141,fr463],[2,1,3,1,3]⟩]
private theorem frk4000:FQ.allOk 4 frc4000=true:=by decide +kernel
@[reducible] private noncomputable def frc5000:List FQ.C:=[⟨[fr154,fr155,fr156,fr157,fr158,fr159],[2,4,4,1,2,2]⟩,⟨[fr154,fr155,fr187,fr157,fr188,fr189],[2,4,4,1,2,2]⟩,⟨[fr154,fr155,fr220,fr157,fr221,fr222],[2,4,4,1,2,2]⟩,⟨[fr403,fr404,fr405,fr406,fr202],[2,2,1,1,1]⟩,⟨[fr250,fr92,fr414,fr415,fr416],[-2,2,1,2,2]⟩]
private theorem frk5000:FQ.allOk 5 frc5000=true:=by decide +kernel
@[reducible] private noncomputable def frc6000:List FQ.C:=[⟨[fr168,fr169,fr170,fr157,fr171,fr158,fr172],[2,4,4,1,2,2,2]⟩,⟨[fr168,fr169,fr229,fr157,fr230,fr221,fr172],[2,4,4,1,2,2,2]⟩,⟨[fr168,fr169,fr235,fr157,fr236,fr221,fr172],[2,4,4,1,2,2,2]⟩,⟨[fr250,fr251,fr4,fr252,fr151,fr253],[-3,1,1,1,2,1]⟩,⟨[fr301,fr302,fr23,fr303,fr304],[4,4,4,1,4]⟩,⟨[fr356,fr363,fr344,fr33,fr23,fr7,fr357],[1,6,2,6,2,14,4]⟩,⟨[fr387,fr388,fr92,fr23,fr16,fr389,fr151],[-4,1,3,3,3,6,5]⟩,⟨[fr250,fr251,fr113,fr433,fr253],[-5,1,1,1,1]⟩]
private theorem frk6000:FQ.allOk 6 frc6000=true:=by decide +kernel
@[reducible] private noncomputable def frc8000:List FQ.C:=[⟨[fr342,fr343,fr344,fr33,fr345,fr23,fr7,fr34,fr346],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr347,fr343,fr344,fr33,fr345,fr23,fr7,fr34,fr346],[1,-1,2,6,5,2,14,1,2]⟩,⟨[fr356,fr343,fr344,fr23,fr7,fr34,fr346,fr63,fr357],[1,-6,2,2,8,6,12,6,10]⟩,⟨[fr356,fr343,fr344,fr33,fr23,fr7,fr34,fr346,fr358],[1,-6,2,6,2,14,6,12,10]⟩]
private theorem frk8000:FQ.allOk 8 frc8000=true:=by decide +kernel
@[reducible] private noncomputable def frc9000:List FQ.C:=[⟨[fr42,fr43,fr33,fr23,fr7,fr44,fr45,fr46,fr47,fr48],[-3,1,3,1,7,3,6,1,5,5]⟩]
private theorem frk9000:FQ.allOk 9 frc9000=true:=by decide +kernel
@[reducible] private noncomputable def frc11000:List FQ.C:=[⟨[fr42,fr43,fr49,fr23,fr7,fr44,fr45,fr50,fr46,fr51],[-3,1,3,1,7,3,6,3,1,8]⟩,⟨[fr64,fr65,fr66,fr67,fr23,fr16,fr8,fr68,fr69,fr70,fr71,fr72],[140,180,55,21,21,6,19,60,3,30,12,3]⟩,⟨[fr91,fr92,fr93,fr23,fr94,fr95,fr96,fr97],[8,4,6,10,5,2,2,10]⟩,⟨[fr111,fr112,fr113,fr23,fr114,fr115,fr116,fr117],[-5,5,5,5,6,3,1,12]⟩,⟨[fr136,fr137,fr4,fr138,fr94,fr139,fr140,fr141,fr142,fr143],[6,12,8,4,3,12,6,4,6,6]⟩,⟨[fr144,fr145,fr146,fr147,fr148,fr149,fr150,fr141,fr151],[-10,12,5,10,2,18,10,5,29]⟩,⟨[fr91,fr178,fr138,fr94,fr96,fr141,fr142,fr179],[8,2,5,5,2,5,10,11]⟩,⟨[fr136,fr137,fr4,fr138,fr94,fr182,fr183,fr141,fr184,fr143],[6,12,8,4,3,12,6,4,6,6]⟩,⟨[fr144,fr145,fr146,fr185,fr148,fr150,fr141,fr186,fr151],[-10,12,5,10,2,10,5,18,11]⟩,⟨[fr190,fr191,fr192,fr138,fr94,fr193,fr141,fr142,fr179],[-2,12,2,10,9,4,10,18,22]⟩,⟨[fr136,fr137,fr138,fr94,fr198,fr199,fr63,fr141,fr184,fr200],[-30,420,40,255,120,3,526,100,390,6]⟩,⟨[fr91,fr138,fr94,fr203,fr96,fr63,fr141,fr184],[8,2,5,2,2,6,2,10]⟩,⟨[fr136,fr137,fr138,fr94,fr206,fr198,fr207,fr141,fr184,fr179],[-2,12,10,9,2,4,2,10,18,22]⟩,⟨[fr169,fr211,fr146,fr212,fr213,fr141,fr151],[8,10,5,2,8,5,19]⟩,⟨[fr136,fr137,fr4,fr138,fr94,fr214,fr215,fr141,fr216,fr143],[6,12,8,4,3,12,6,4,6,6]⟩,⟨[fr144,fr145,fr146,fr217,fr148,fr213,fr150,fr141,fr151],[-10,12,5,10,2,18,10,5,29]⟩,⟨[fr111,fr91,fr225,fr226,fr227,fr116,fr63,fr228],[-2,12,8,2,9,4,20,18]⟩,⟨[fr136,fr137,fr138,fr94,fr242,fr198,fr207,fr141,fr216,fr179],[-2,12,10,9,2,4,2,10,18,22]⟩,⟨[fr144,fr145,fr146,fr243,fr148,fr244,fr150,fr141,fr151],[-10,12,5,10,2,18,10,5,29]⟩,⟨[fr388,fr92,fr113,fr23,fr16,fr422,fr423],[1,2,1,3,3,4,6]⟩,⟨[fr42,fr43,fr33,fr23,fr7,fr44,fr424,fr425,fr426,fr48],[-3,1,3,1,7,3,6,1,5,5]⟩,⟨[fr111,fr431,fr92,fr113,fr23,fr432,fr433,fr434],[3,2,4,2,6,2,3,3]⟩,⟨[fr435,fr388,fr92,fr23,fr16,fr434,fr151],[-4,1,3,3,3,6,5]⟩,⟨[fr436,fr388,fr92,fr23,fr16,fr434,fr151],[-4,1,3,3,3,6,5]⟩]
private theorem frk11000:FQ.allOk 11 frc11000=true:=by decide +kernel
@[reducible] private noncomputable def frc11001:List FQ.C:=[⟨[fr388,fr92,fr23,fr16,fr437,fr434,fr151],[1,3,3,3,4,6,5]⟩,⟨[fr250,fr111,fr251,fr92,fr432,fr434,fr151,fr253],[-5,-1,-1,1,2,3,3,1]⟩,⟨[fr42,fr43,fr49,fr23,fr7,fr424,fr448,fr449,fr425,fr450],[-3,1,3,1,7,6,3,3,1,8]⟩,⟨[fr111,fr453,fr4,fr146,fr454,fr252,fr141,fr48],[3,6,8,1,9,3,4,6]⟩,⟨[fr455,fr456,fr138,fr457,fr458,fr198,fr207,fr63,fr141,fr459],[60,3,13,45,9,18,9,73,13,90]⟩,⟨[fr466,fr432,fr467,fr468,fr469,fr470,fr63,fr202],[-5,6,5,1,9,5,5,7]⟩,⟨[fr453,fr138,fr457,fr471,fr96,fr63,fr141,fr472],[8,2,5,2,2,6,2,10]⟩,⟨[fr111,fr453,fr477,fr146,fr116,fr63,fr141,fr478],[12,36,27,2,3,11,2,12]⟩,⟨[fr154,fr489,fr490,fr491,fr492,fr493],[2,2,4,5,1,1]⟩,⟨[fr250,fr111,fr251,fr453,fr4,fr454,fr252,fr253],[-1,2,5,4,5,6,3,1]⟩]
private theorem frk11001:FQ.allOk 11 frc11001=true:=by decide +kernel
@[reducible] private noncomputable def frc13000:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[-556898835,46448044,1345825938,8000,390619331,276199528,24544047,1133834736,46432044,35062294,11038815,247833751,11038815,1]⟩,⟨[fr0,fr14,fr3,fr4,fr15,fr5,fr6,fr7,fr16,fr8,fr11,fr17,fr13],[-649794923,1345825938,11046815,1851418987,35062294,276199528,24544047,948042560,92896088,2738083920,294281795,1507247700,1]⟩,⟨[fr18,fr19,fr1,fr2,fr15,fr5,fr6,fr7,fr8,fr20,fr21,fr22,fr12,fr13],[556898835,1206398732,294281795,1747476084,35062294,276199528,24544047,3629925163,46432044,72278148,958548981,11046815,11046815,1]⟩,⟨[fr1,fr2,fr4,fr23,fr15,fr5,fr6,fr7,fr8,fr24,fr22,fr25,fr12,fr13],[330420869,504938278,649499897,36139074,35062294,276199528,24544047,587950716,46432044,283988825,11046815,556898835,11046815,1]⟩,⟨[fr0,fr26,fr2,fr4,fr15,fr5,fr6,fr7,fr8,fr10,fr27,fr11,fr12,fr13],[-556898835,92896088,1345825938,251275199,35062294,276199528,24544047,948042560,46432044,127158925,23216022,294281795,34262837,1]⟩,⟨[fr0,fr1,fr26,fr4,fr23,fr15,fr5,fr6,fr7,fr8,fr28,fr29,fr25,fr13],[3944635515,2945969726,1301670678,1890594732,1474560751,175311470,1380997640,122720235,3065832324,232160220,1356904753,1301670678,6729129690,5]⟩,⟨[fr0,fr1,fr2,fr4,fr15,fr5,fr6,fr7,fr8,fr28,fr11,fr25,fr13],[-512743575,68525674,1301670678,412696961,35062294,276199528,24544047,1133834736,46432044,11046815,225756121,44155260,1]⟩,⟨[fr18,fr26,fr2,fr15,fr5,fr6,fr7,fr8,fr10,fr27,fr11,fr25,fr12,fr13],[305623636,649794923,788927103,35062294,276199528,24544047,139868526,46432044,684057760,23216022,294281795,251275199,34262837,1]⟩,⟨[fr1,fr26,fr2,fr4,fr15,fr5,fr6,fr7,fr8,fr28,fr29,fr11,fr25,fr13],[273623104,102548715,788927103,515245676,35062294,276199528,24544047,928737306,46432044,113595530,102548715,20658691,556898835,1]⟩,⟨[fr0,fr26,fr2,fr15,fr5,fr6,fr7,fr8,fr10,fr30,fr27,fr11,fr12,fr13],[-26004837990,27582429811,88913961851,2349173698,18505368376,1141900751,61006099530,3110946948,12288775960,251275199,4068225464,19716880265,4808362069,67]⟩,⟨[fr0,fr18,fr1,fr26,fr2,fr15,fr5,fr7,fr8,fr31,fr11,fr25,fr12,fr13],[582127990,472990152,583745028,1695989660,1977488096,70124588,552399056,3275727824,92864088,24544047,4818562,118453393,22093630,2]⟩,⟨[fr32,fr1,fr33,fr2,fr15,fr5,fr7,fr8,fr34,fr35,fr10,fr11,fr12,fr13],[49088094,191040276,1231405192,2888068252,70124588,552399056,4284484168,92864088,245504470,655107023,71181724,397523314,22093630,2]⟩,⟨[fr1,fr3,fr4,fr15,fr5,fr6,fr8,fr36,fr20,fr37,fr11,fr25,fr13],[137051348,22093630,825393922,70124588,552399056,49088094,92864088,788927103,1469506620,1133834736,451512242,2691651876,2]⟩,⟨[fr0,fr14,fr18,fr1,fr2,fr3,fr5,fr6,fr7,fr9,fr10,fr11,fr12,fr394],[-7598529172,135178206,1046837612,523514812,18855869698,329346509,3816868356,331106532,1047257636,805286616,73260799,1046852000,73260799,12]⟩,⟨[fr18,fr1,fr2,fr3,fr15,fr5,fr6,fr7,fr16,fr20,fr263,fr395,fr394],[1613479232,261727802,1726168354,67101218,111684735,636144726,55184422,4495342960,172584768,2530952492,22529701,1613481630,2]⟩,⟨[fr0,fr396,fr3,fr4,fr15,fr5,fr6,fr263,fr11,fr81,fr397,fr265,fr394],[1987896156,3428822622,67101218,3167097218,111684735,636144726,55184422,22529701,261727802,6679289172,3428790620,3339647586,2]⟩,⟨[fr0,fr18,fr398,fr2,fr15,fr5,fr6,fr263,fr399,fr11,fr81,fr22,fr12,fr394],[-1616376686,86275184,261757406,3253372402,111684735,636144726,55184422,22529701,108349002,261727802,86269184,175450220,175450220,2]⟩,⟨[fr0,fr18,fr398,fr2,fr15,fr5,fr6,fr7,fr371,fr263,fr21,fr11,fr394],[-1440926466,261725404,261757406,3428822622,111684735,636144726,55184422,440081476,67101218,22529701,350900440,261727802,2]⟩,⟨[fr0,fr18,fr1,fr2,fr15,fr5,fr6,fr24,fr263,fr11,fr81,fr22,fr12,fr394],[-4000568240,322115152,261757406,9299891994,335054205,1908434178,165553266,396935612,67589103,523426000,68938752,201303654,201303654,6]⟩,⟨[fr0,fr368,fr400,fr369,fr3,fr4,fr15,fr5,fr6,fr401,fr11,fr22,fr276,fr394],[-2434874544,3339644586,1669823793,1714411311,33550609,1583548609,67107218,318072363,27592211,3384251105,130863901,1714411311,22529701,1]⟩,⟨[fr0,fr18,fr1,fr26,fr289,fr23,fr15,fr5,fr6,fr7,fr263,fr402,fr12,fr394],[12599910178,10018942758,6768472606,13605997970,6903650812,5983289200,335054205,1908434178,165553266,17054965666,67589103,10220253606,201303654,6]⟩,⟨[fr0,fr225,fr1,fr4,fr15,fr5,fr6,fr24,fr263,fr10,fr81,fr25,fr12,fr394],[1591965918,2509436780,261727802,2509439178,111684735,636144726,55184422,306787204,22529701,67101218,5632377964,3032860382,67101218,2]⟩,⟨[fr368,fr400,fr3,fr4,fr15,fr5,fr6,fr401,fr20,fr11,fr276,fr17,fr394],[1898718120,1669823793,33550609,863085376,67107218,318072363,27592211,949376561,720463233,130863901,22529701,993948078,1]⟩,⟨[fr0,fr1,fr4,fr23,fr15,fr5,fr6,fr24,fr263,fr10,fr81,fr25,fr12,fr394],[2266460974,3294620186,7194,2509436780,335054205,1908434178,165553266,3429798392,67589103,201303654,6859386772,6589144366,201303654,6]⟩]
private theorem frk13000:FQ.allOk 13 frc13000=true:=by decide +kernel
@[reducible] private noncomputable def frc13001:List FQ.C:=[⟨[fr0,fr225,fr4,fr15,fr5,fr6,fr24,fr263,fr10,fr11,fr81,fr25,fr12,fr394],[1853693720,3294620186,3032894782,111684735,636144726,55184422,45059402,22529701,67101218,261727802,6679289172,3294588184,67101218,2]⟩,⟨[fr0,fr18,fr225,fr1,fr26,fr2,fr15,fr5,fr6,fr263,fr30,fr11,fr12,fr394],[-51198042836,19648043296,14053603508,6019153274,31204205666,188535280722,7036138305,40077117738,2590829026,1419371163,442894780,10469698252,4227376734,126]⟩,⟨[fr0,fr18,fr225,fr1,fr26,fr2,fr23,fr15,fr5,fr263,fr31,fr25,fr12,fr394],[3605577082,3152954492,2605652236,1520354454,5593060656,5401747604,735171048,335054205,1908434178,67589103,82776633,1050357497,201303654,6]⟩,⟨[fr32,fr18,fr1,fr2,fr15,fr5,fr34,fr407,fr263,fr10,fr11,fr40,fr12,fr394],[55184422,2569346108,65309442,1924352648,111684735,636144726,1209235592,875891479,22529701,122285640,196418360,1726183432,67101218,2]⟩,⟨[fr18,fr1,fr298,fr3,fr4,fr23,fr15,fr5,fr6,fr408,fr300,fr25,fr394],[6502814636,3383763220,3116334118,201303654,3386487712,2598579814,402643308,1908434178,165553266,2848129683,135178206,3516128122,6]⟩]
private theorem frk13001:FQ.allOk 13 frc13001=true:=by decide +kernel
@[reducible] private noncomputable def frc14000:List FQ.C:=[⟨[fr1,fr38,fr3,fr4,fr23,fr15,fr5,fr6,fr16,fr8,fr34,fr39,fr40,fr41],[649794923,888038940,22093630,2164945104,61231333,70124588,552399056,49088094,512743575,92864088,622904960,12000,1065110631,2]⟩,⟨[fr52,fr1,fr3,fr4,fr23,fr15,fr6,fr7,fr8,fr39,fr53,fr54,fr55,fr41],[2378724352,1004831800,22093630,1276906164,416268210,70124588,49088094,532108568,92864088,552411056,355036877,552399056,1510943900,2]⟩,⟨[fr56,fr1,fr38,fr4,fr23,fr15,fr6,fr8,fr34,fr39,fr57,fr54,fr58,fr12,fr41],[22093630,649794923,888038940,3230055735,61231333,70124588,49088094,92864088,2222852796,508223796,1599947836,552399056,1043017001,22093630,2]⟩,⟨[fr56,fr59,fr1,fr38,fr23,fr15,fr6,fr7,fr8,fr39,fr57,fr54,fr60,fr12,fr41],[11046815,387309588,1233715550,1555445868,939433755,35062294,24544047,4746698752,46432044,254111898,799973918,276199528,1817636177,11046815,1]⟩,⟨[fr56,fr59,fr61,fr1,fr38,fr4,fr15,fr6,fr8,fr39,fr53,fr54,fr11,fr12,fr41],[22093630,401204595,1911400316,494068683,1510943900,4225644508,70124588,49088094,92864088,508223796,799973918,552399056,94494907,22093630,2]⟩,⟨[fr73,fr56,fr74,fr38,fr5,fr7,fr8,fr75,fr76,fr77,fr27,fr11,fr78,fr12,fr41],[4467126042,6141291449,1953862714,2832054899,276199528,1088445583,165644726,2396478866,24544047,63113894,145936257,294281795,3161400929,156983072,1]⟩,⟨[fr73,fr56,fr74,fr79,fr4,fr5,fr8,fr34,fr76,fr77,fr80,fr11,fr81,fr12,fr41],[3231717634,4045001151,1214566667,4894670409,5444899728,828598584,496934178,2973525680,73632141,189341682,875617542,882845385,5230827948,33140445,3]⟩,⟨[fr73,fr56,fr74,fr32,fr38,fr5,fr7,fr8,fr75,fr76,fr27,fr11,fr78,fr12,fr41],[23240457324,32405149682,10392448510,126227788,16913074838,2209596224,2964200310,1072702232,11819062277,70124588,662578904,2354254360,14624959346,750953424,8]⟩,⟨[fr73,fr56,fr74,fr79,fr3,fr4,fr5,fr8,fr34,fr76,fr11,fr82,fr81,fr83,fr41],[853199362,1034367573,303882446,1631556803,11046815,2117885905,276199528,291872514,1182074631,24544047,294281795,63113894,1743609316,313966144,1]⟩,⟨[fr73,fr56,fr74,fr79,fr84,fr5,fr8,fr85,fr76,fr80,fr11,fr82,fr81,fr12,fr41],[2396618174,2342790953,736341301,1631556803,1814966576,276199528,291872514,164101868,24544047,1942737222,294281795,63113894,1743609316,11046815,1]⟩,⟨[fr73,fr56,fr74,fr79,fr86,fr87,fr4,fr5,fr76,fr88,fr80,fr11,fr81,fr12,fr41],[284299030,1348333717,603090601,1631556803,974880067,594705136,1220261440,276199528,24544047,1037993961,1481282786,294281795,1148904180,11046815,1]⟩,⟨[fr73,fr56,fr74,fr32,fr79,fr4,fr5,fr8,fr34,fr89,fr80,fr11,fr81,fr12,fr41],[2053603378,2866886895,920038103,73632141,2538441897,511546281,828598584,349669896,2973525680,105186882,286560414,882845385,5230827948,33140445,3]⟩,⟨[fr73,fr56,fr32,fr4,fr5,fr8,fr34,fr75,fr90,fr76,fr27,fr11,fr81,fr12,fr41],[8890083168,4445047584,31556947,3566067673,552399056,268175558,9906349674,1126645651,8276193092,17531147,4303741272,588563590,3487218632,4325834902,2]⟩,⟨[fr73,fr74,fr32,fr38,fr5,fr8,fr75,fr28,fr85,fr76,fr80,fr29,fr11,fr81,fr41],[86154979780,14021515727,1262277880,77223743621,22095962240,10727022320,45065826040,47716799661,35560380672,701245880,73124796730,46833054461,23542543600,62265001659,80]⟩,⟨[fr73,fr56,fr79,fr4,fr5,fr8,fr34,fr28,fr90,fr76,fr11,fr98,fr81,fr99,fr41],[245434470,122720235,1631556803,3029533243,276199528,291872514,1789839523,11046815,911647338,24544047,294281795,63113894,1743609316,1225613482,1]⟩,⟨[fr73,fr56,fr79,fr100,fr38,fr5,fr8,fr85,fr76,fr101,fr11,fr98,fr81,fr12,fr41],[21194375024,936369350,11420897621,15650131236,2945365204,1933396696,2043107598,4830419581,171808329,12862819253,2059972565,441797258,9259900008,77327705,7]⟩,⟨[fr73,fr56,fr4,fr5,fr8,fr34,fr75,fr102,fr85,fr76,fr11,fr98,fr81,fr12,fr41],[5088853752,267534100,366819546,552399056,583745028,4587987506,1631556803,554704360,1138449388,49088094,588563590,126227788,3487218632,22093630,2]⟩,⟨[fr73,fr56,fr79,fr4,fr5,fr34,fr105,fr85,fr76,fr77,fr101,fr11,fr81,fr12,fr41],[6195907168,668835250,8157784015,9074832880,1380997640,6575298356,828223630,1214566667,122720235,315569470,244795903,1471408975,8718046580,55234075,5]⟩,⟨[fr73,fr56,fr4,fr5,fr34,fr105,fr75,fr102,fr85,fr76,fr77,fr11,fr81,fr12,fr41],[5088853752,267534100,366819546,552399056,4587987506,331289452,1631556803,554704360,1138449388,49088094,126227788,588563590,3487218632,22093630,2]⟩,⟨[fr73,fr56,fr32,fr38,fr5,fr7,fr8,fr75,fr28,fr90,fr76,fr11,fr106,fr107,fr41],[412238848008,206119484004,13787986817,381984261027,5523990560,347112074707,2681755580,65156125898,220936300,352210277860,175311470,5885635900,13472417347,191454939837,20]⟩,⟨[fr73,fr56,fr32,fr118,fr38,fr5,fr8,fr75,fr85,fr76,fr101,fr11,fr81,fr12,fr41],[18627968208,706531560,157784735,15717191471,3688367995,2761995280,1340877790,5633228255,4303741272,87655735,13069897459,2942817950,13747725165,110468150,10]⟩,⟨[fr73,fr56,fr32,fr38,fr5,fr7,fr8,fr75,fr102,fr119,fr85,fr11,fr106,fr12,fr41],[327813638622,11820413025,9809892695,347365798626,50268314096,30028903114,21213307024,98370908773,47973058745,6381337508,76043476143,53559286690,5342876141,2010520330,182]⟩,⟨[fr73,fr56,fr32,fr38,fr5,fr7,fr8,fr75,fr28,fr90,fr76,fr11,fr120,fr107,fr41],[412238848008,206119484004,13787986817,381984261027,5523990560,347112074707,2681755580,65156125898,220936300,352210277860,175311470,5885635900,13472417347,191454939837,20]⟩,⟨[fr56,fr32,fr121,fr38,fr5,fr8,fr39,fr75,fr122,fr76,fr11,fr120,fr81,fr99,fr41],[-31300831856,1228586533,33055352799,10820184343,3314394336,1609053348,62601735712,10916853310,132561780,105186882,3531381540,1039244851,10103127449,70442055572,12]⟩]
private theorem frk14000:FQ.allOk 14 frc14000=true:=by decide +kernel
@[reducible] private noncomputable def frc14001:List FQ.C:=[⟨[fr73,fr56,fr79,fr123,fr100,fr38,fr5,fr8,fr122,fr85,fr76,fr101,fr11,fr81,fr41],[32460866714,613590145,14005850082,220898629,25197103717,7231881820,3866793392,1877228906,154655410,7808442606,122718029,19575200837,4119945130,17178648604,14]⟩,⟨[fr73,fr56,fr32,fr38,fr5,fr8,fr34,fr75,fr102,fr119,fr85,fr11,fr81,fr12,fr41],[14841240456,355908620,245440470,6756318720,2761995280,1165566320,10685752282,4230736495,2577169424,350622940,3532370804,2942817950,10679774440,110468150,10]⟩,⟨[fr79,fr124,fr4,fr5,fr8,fr34,fr39,fr28,fr90,fr119,fr11,fr81,fr99,fr41],[649794923,24544047,1851418987,276199528,116556632,1544399053,6000,11046815,788927103,35062294,294281795,1743609316,857452777,1]⟩,⟨[fr73,fr56,fr79,fr124,fr100,fr38,fr5,fr8,fr85,fr76,fr101,fr11,fr81,fr12,fr41],[32858552054,768245555,14005850082,220898629,25462227277,7342349970,3866793392,1877228906,7830536236,122718029,19508919947,4119945130,17068180454,154655410,14]⟩,⟨[fr73,fr56,fr124,fr4,fr5,fr8,fr34,fr75,fr102,fr119,fr85,fr11,fr81,fr12,fr41],[2438096676,22093630,49088094,710436204,552399056,233113264,3213520874,649794923,505616266,70124588,598480354,588563590,3487218632,22093630,2]⟩,⟨[fr73,fr56,fr38,fr125,fr3,fr4,fr15,fr5,fr8,fr75,fr126,fr11,fr127,fr12,fr41],[51150525080,25575352540,1098177368,21565981132,3640092,28375471840,1051868820,8285985840,1392961320,17110137945,368160705,8828453850,12802525528,327764358,30]⟩,⟨[fr73,fr56,fr74,fr3,fr4,fr15,fr5,fr8,fr128,fr75,fr129,fr11,fr81,fr130,fr41],[30690315048,40384243980,12519516228,198842670,6846636508,631121292,4971591504,835776792,5760718136,10266082767,220896423,5297072310,41563614284,5034659526,18]⟩,⟨[fr73,fr56,fr4,fr15,fr5,fr8,fr128,fr131,fr75,fr132,fr133,fr11,fr81,fr12,fr41],[30690315048,15345211524,19366152736,631121292,4971591504,835776792,18280234364,7683699372,10266082767,20621103996,220896423,5297072310,29044098056,198842670,18]⟩,⟨[fr73,fr56,fr4,fr15,fr5,fr8,fr128,fr75,fr85,fr134,fr135,fr11,fr81,fr12,fr41],[9965047104,-670040520,1391488636,210373764,1657197168,278592264,2280847088,3422027589,2826291036,73632141,397586868,1765690770,14215145804,66280890,6]⟩,⟨[fr73,fr56,fr163,fr15,fr5,fr8,fr128,fr75,fr164,fr85,fr134,fr141,fr81,fr165,fr41],[3295170012,-245440470,1686815666,70124588,552399056,92864088,245132610,1140675863,22093630,946515738,24544047,588563590,4223232182,172297490,2]⟩,⟨[fr73,fr56,fr180,fr4,fr15,fr5,fr8,fr128,fr85,fr134,fr181,fr11,fr81,fr12,fr41],[22449014808,-3350202600,34220275890,27489608714,1051868820,8285985840,1392961320,4560180262,7287400002,368160705,8831989518,8828453850,64231673842,331404450,30]⟩,⟨[fr73,fr56,fr180,fr15,fr5,fr8,fr85,fr134,fr194,fr11,fr195,fr81,fr25,fr12,fr41],[131974244436,-48483160850,304969792680,5609967040,44191924480,7429127040,57235381534,5025065125,151196350506,47085087200,6123082730,379478793060,116852680438,1767490400,160]⟩,⟨[fr56,fr180,fr196,fr197,fr4,fr15,fr5,fr8,fr39,fr85,fr194,fr11,fr81,fr12,fr41],[-858155673,649794923,869202488,24544047,135810537,35062294,276199528,46432044,343830586,343121690,1441715330,294281795,1743609316,11046815,1]⟩,⟨[fr73,fr56,fr163,fr204,fr4,fr15,fr5,fr8,fr85,fr134,fr205,fr11,fr81,fr12,fr41],[17002204692,933874946,12329919580,20532165534,13965545420,631121292,4971591504,835776792,3783640700,220896423,2943996506,5297072310,35802896148,3142839176,18]⟩,⟨[fr56,fr204,fr4,fr15,fr5,fr8,fr39,fr208,fr134,fr209,fr29,fr11,fr81,fr210,fr41],[-2107036226,2281351726,3653749880,70124588,552399056,92864088,4214084452,1883689386,24544047,529182020,1861595756,588563590,3978099572,4312822720,2]⟩,⟨[fr73,fr56,fr237,fr15,fr5,fr8,fr85,fr134,fr238,fr11,fr239,fr81,fr25,fr12,fr41],[297666169692,68191159846,413910660234,4137350692,32591544304,5478981192,40321139500,8430871483,151196350506,34725251810,13965545420,374363328948,167446890220,152499874676,118]⟩,⟨[fr73,fr56,fr163,fr237,fr4,fr15,fr5,fr8,fr85,fr134,fr11,fr81,fr240,fr12,fr41],[7483004936,-1116734200,7504176768,11406758630,6123082730,350622940,2761995280,464320440,2429133334,122720235,2942817950,19890497860,2943996506,110468150,10]⟩,⟨[fr73,fr56,fr163,fr241,fr237,fr4,fr15,fr5,fr8,fr134,fr238,fr11,fr81,fr12,fr41],[4411560988,2205786494,529182020,3783640700,2281351726,3653749880,70124588,552399056,92864088,24544047,2429133334,588563590,3978099572,2451226964,2]⟩,⟨[fr73,fr56,fr32,fr4,fr15,fr5,fr8,fr128,fr75,fr245,fr11,fr81,fr12,fr246,fr41],[7207093056,3603552528,49088094,7803595944,70124588,552399056,92864088,2811244442,846147299,6873701332,588563590,6298463074,22093630,3532370804,2]⟩,⟨[fr73,fr56,fr32,fr163,fr237,fr15,fr5,fr8,fr245,fr85,fr11,fr247,fr81,fr12,fr41],[140976394482,6903023675,5025065125,210890244244,150665657910,5960589980,46953919760,7893447480,13849264053,31792841783,50027905150,852577135,296413583720,1877958550,170]⟩,⟨[fr73,fr163,fr237,fr248,fr249,fr4,fr15,fr5,fr8,fr245,fr85,fr11,fr81,fr12,fr41],[3429781108,6007089711,3248974615,122720235,55234075,4969831050,175311470,1380997640,232160220,514824407,857452777,1471408975,8718046580,55234075,5]⟩,⟨[fr73,fr56,fr74,fr38,fr4,fr15,fr5,fr8,fr34,fr75,fr85,fr254,fr11,fr12,fr41],[14157152536,9123167700,2773521800,10461655896,1400879076,210373764,1657197168,278592264,6237739052,4894670409,1751235084,147264282,1765690770,66280890,6]⟩,⟨[fr255,fr256,fr56,fr74,fr1,fr3,fr4,fr23,fr15,fr6,fr7,fr8,fr34,fr127,fr41],[-552399056,-184166352,552367056,184122352,649794923,22093630,1276906164,61231333,70124588,49088094,1162935360,92864088,1695066252,512743575,2]⟩,⟨[fr257,fr56,fr74,fr1,fr3,fr4,fr23,fr15,fr6,fr7,fr8,fr34,fr258,fr127,fr41],[-100000,1657101168,552367056,1949384769,66280890,3830718492,183693999,210373764,147264282,3488806080,278592264,5085198756,552399056,1538230725,6]⟩]
private theorem frk14001:FQ.allOk 14 frc14001=true:=by decide +kernel
@[reducible] private noncomputable def frc14002:List FQ.C:=[⟨[fr56,fr74,fr1,fr3,fr4,fr23,fr15,fr6,fr7,fr8,fr34,fr259,fr54,fr127,fr41],[552367056,184122352,649794923,22093630,1276906164,61231333,70124588,49088094,1162935360,92864088,1695066252,184166352,368232704,512743575,2]⟩,⟨[fr1,fr38,fr3,fr23,fr15,fr5,fr6,fr16,fr34,fr409,fr410,fr81,fr40,fr411],[720463233,22527303,67101218,458735431,134214436,636144726,55184422,608790498,1700086569,12000,22529701,3774908937,1267432923,2]⟩,⟨[fr368,fr1,fr38,fr3,fr4,fr23,fr15,fr5,fr6,fr412,fr409,fr413,fr276,fr411],[384911804,1142940874,1722613872,67101218,1722616270,881213072,134214436,636144726,55184422,1053797840,12000,422477641,45059402,2]⟩,⟨[fr32,fr417,fr38,fr87,fr3,fr4,fr15,fr5,fr8,fr409,fr413,fr21,fr11,fr25,fr411],[27592211,2045517843,3312052375,27592211,33550609,4040242443,67107218,318072363,60246932,6000,552158461,154940361,130863901,2578093589,1]⟩,⟨[fr32,fr38,fr87,fr3,fr4,fr5,fr8,fr409,fr418,fr419,fr21,fr11,fr25,fr40,fr411],[230445705,39845289327,230445705,402607308,21151745653,3816868356,18337395,72000,5915634398,33553609,3469857564,1570366812,32749017954,25351500732,12]⟩,⟨[fr1,fr38,fr3,fr4,fr23,fr15,fr5,fr6,fr409,fr24,fr263,fr420,fr40,fr411],[5045818334,13213172524,335506090,10326180176,3737179324,558423675,3180723630,275922110,60000,4600103164,112648505,2887004338,4893662446,10]⟩,⟨[fr421,fr1,fr38,fr87,fr3,fr4,fr15,fr5,fr6,fr409,fr11,fr25,fr40,fr12,fr411],[1893960597,133714551,9461545853,22529701,78122126,11096632895,201321654,954217089,82776633,18000,258877152,6877625045,2848129683,22529701,3]⟩,⟨[fr427,fr56,fr74,fr32,fr428,fr33,fr5,fr8,fr429,fr76,fr430,fr11,fr81,fr12,fr411],[12429182140,17104826754,5445108842,64892439,10179932090,4013980785,1908434178,871430064,4434175995,100660827,11181147032,785183406,16023886731,201303654,6]⟩,⟨[fr427,fr56,fr428,fr125,fr3,fr15,fr5,fr429,fr263,fr132,fr126,fr430,fr11,fr81,fr411],[4808421172,2404216586,4093963152,1124182298,67101218,111684735,636144726,1272307453,22529701,1004112178,27592211,2606655930,261727802,5675176994,2]⟩,⟨[fr427,fr56,fr74,fr3,fr15,fr5,fr128,fr429,fr263,fr129,fr430,fr11,fr81,fr25,fr411],[9064986124,15253065846,5360277392,201303654,335054205,1908434178,3372546894,3816922359,67589103,82776633,3578494422,785183406,25065947070,6479081416,6]⟩,⟨[fr56,fr1,fr33,fr38,fr3,fr23,fr5,fr6,fr7,fr8,fr272,fr409,fr263,fr438,fr411],[-949376561,1943324639,3254254471,861306936,33550609,1812460738,318072363,27592211,8549215377,111684735,949376561,1898759122,67107218,3166186045,1]⟩,⟨[fr56,fr439,fr349,fr3,fr23,fr15,fr5,fr6,fr272,fr409,fr440,fr263,fr441,fr81,fr411],[-3347883348,5062291062,1714412510,134202436,2905369416,223369470,1272289452,110368844,1633470838,6695790696,2804631575,45059402,5159640254,6500928304,4]⟩,⟨[fr1,fr38,fr3,fr23,fr5,fr6,fr7,fr8,fr34,fr409,fr444,fr445,fr446,fr411],[993948078,1267431724,33550609,863084177,318072363,27592211,1903579450,111684735,543251773,6000,949376561,67107218,1267432923,1]⟩,⟨[fr427,fr56,fr447,fr3,fr4,fr5,fr6,fr8,fr34,fr440,fr445,fr11,fr81,fr12,fr411],[178262068,89143034,6768502210,45059402,6334194436,1272289452,110368844,446738940,3445227744,1943324639,268428872,523455604,13358578344,89143034,4]⟩,⟨[fr56,fr1,fr38,fr23,fr5,fr6,fr34,fr409,fr9,fr317,fr440,fr81,fr48,fr12,fr411],[-632278704,1353700442,632276306,1091972640,636144726,55184422,1090337566,1264569408,134214436,699379922,633237209,632211098,45059402,67101218,2]⟩,⟨[fr1,fr38,fr3,fr23,fr5,fr6,fr7,fr8,fr34,fr409,fr444,fr263,fr446,fr411],[993948078,1267431724,33550609,863084177,318072363,27592211,1903579450,111684735,543251773,6000,949376561,67107218,1267432923,1]⟩,⟨[fr427,fr56,fr447,fr3,fr4,fr15,fr5,fr6,fr34,fr440,fr263,fr11,fr81,fr130,fr411],[178262068,89143034,6768502210,134202436,6334194436,223369470,1272289452,110368844,3445227744,1943324639,45059402,523455604,13358578344,89143034,4]⟩,⟨[fr451,fr1,fr4,fr23,fr15,fr5,fr6,fr34,fr409,fr371,fr440,fr263,fr81,fr411],[1053797840,1142940874,2398,881213072,111684735,636144726,55184422,1722613872,12000,67101218,422477641,22529701,2107525676,2]⟩,⟨[fr56,fr32,fr1,fr33,fr23,fr15,fr5,fr7,fr409,fr440,fr263,fr374,fr25,fr12,fr411],[-3650536080,55184422,3838131162,2250642108,3576403360,111684735,636144726,7151055864,7301084160,2896930241,22529701,3772821720,5767845146,67101218,2]⟩,⟨[fr427,fr56,fr74,fr32,fr38,fr5,fr8,fr34,fr429,fr85,fr76,fr11,fr81,fr12,fr411],[13096658768,12098752044,3776417272,64892439,4013980785,1908434178,871430064,7500904561,4434175995,1001214942,100660827,785183406,16023886731,201303654,6]⟩,⟨[fr427,fr56,fr125,fr4,fr15,fr5,fr34,fr429,fr452,fr263,fr126,fr11,fr81,fr12,fr411],[4875522390,2437767195,2094743867,2008224356,111684735,636144726,1215829054,1272307453,1587959049,22529701,27592211,261727802,6679289172,67101218,2]⟩,⟨[fr427,fr56,fr4,fr15,fr5,fr128,fr429,fr452,fr263,fr132,fr133,fr11,fr81,fr12,fr411],[14626567170,7313301585,8456331176,335054205,1908434178,7500060655,3816922359,4763877147,67589103,6284231601,82776633,785183406,21253696570,201303654,6]⟩,⟨[fr427,fr56,fr4,fr15,fr5,fr128,fr429,fr452,fr263,fr134,fr27,fr141,fr81,fr12,fr411],[30506095692,15253065846,30414219278,335054205,1908434178,10146648742,3816922359,28583169930,67589103,82776633,15879528522,785183406,31840048918,16080832176,6]⟩,⟨[fr427,fr56,fr460,fr15,fr5,fr28,fr263,fr85,fr134,fr461,fr29,fr63,fr141,fr81,fr411],[5211767684,-7508912018,17812304342,781793145,4453013082,6047165774,157707907,5057418930,193145477,14447315884,5577457248,1671610464,1832094614,50617933744,14]⟩]
private theorem frk14002:FQ.allOk 14 frc14002=true:=by decide +kernel
@[reducible] private noncomputable def frc14003:List FQ.C:=[⟨[fr427,fr56,fr464,fr4,fr15,fr5,fr128,fr429,fr263,fr134,fr465,fr141,fr81,fr12,fr411],[30506095692,15253065846,28583169930,11358772658,335054205,1908434178,618925432,3816922359,67589103,82776633,15879528522,785183406,22312325608,16080832176,6]⟩,⟨[fr427,fr56,fr473,fr4,fr15,fr5,fr128,fr263,fr85,fr134,fr474,fr141,fr81,fr12,fr411],[57252773340,1995587682,68704602462,53405525444,3015487845,17175907602,14447315884,608301927,13315480494,744989697,7633751766,7066650654,209687917468,9445484652,54]⟩,⟨[fr56,fr4,fr15,fr5,fr409,fr429,fr164,fr263,fr134,fr475,fr29,fr141,fr81,fr476,fr411],[-5062293460,3373640598,111684735,636144726,10124598920,1272307453,4853472568,22529701,27592211,618925432,4786371350,261727802,7231133392,10146648742,2]⟩,⟨[fr427,fr56,fr479,fr473,fr15,fr5,fr263,fr85,fr134,fr475,fr63,fr141,fr81,fr12,fr411],[5211767684,-7508912018,6047165774,17812304342,781793145,4453013082,157707907,5057418930,193145477,14447315884,1671610464,1832094614,50617933744,469708526,14]⟩,⟨[fr427,fr56,fr4,fr15,fr5,fr128,fr429,fr480,fr263,fr134,fr481,fr141,fr81,fr12,fr411],[30506095692,15253065846,30414219278,335054205,1908434178,10146648742,3816922359,28583169930,67589103,82776633,15879528522,785183406,31840048918,16080832176,6]⟩,⟨[fr427,fr56,fr163,fr15,fr5,fr429,fr482,fr263,fr85,fr134,fr63,fr141,fr81,fr12,fr411],[11450649072,-626473004,8208591836,335054205,1908434178,3816922359,10328,67589103,3175907770,82776633,5758617056,785183406,21693400176,201293326,6]⟩,⟨[fr427,fr163,fr483,fr4,fr15,fr5,fr429,fr480,fr482,fr263,fr85,fr141,fr81,fr411],[13715230488,18453822056,275922110,11990,558423675,3180723630,3602316165,2983107452,335506090,112648505,3428822622,1308639010,33396445860,10]⟩,⟨[fr427,fr56,fr74,fr38,fr15,fr5,fr34,fr429,fr263,fr85,fr254,fr11,fr81,fr12,fr411],[15865402832,12617891556,3862940524,13165920774,335054205,1908434178,5527700914,5472455019,67589103,1520354454,165553266,785183406,6871946742,201303654,6]⟩,⟨[fr255,fr484,fr56,fr74,fr1,fr3,fr4,fr23,fr15,fr6,fr34,fr263,fr81,fr127,fr411],[-1908434178,-636244730,1908338172,636112724,2161389699,201303654,7194,1376206293,335054205,165553266,5803954340,67589103,3816466332,1893960597,6]⟩,⟨[fr485,fr56,fr74,fr1,fr3,fr4,fr23,fr15,fr6,fr34,fr258,fr263,fr81,fr127,fr411],[-100004,1908338172,636112724,2161389699,201303654,7194,1376206293,335054205,165553266,5803954340,636144726,67589103,3816466332,1893960597,6]⟩,⟨[fr56,fr74,fr1,fr3,fr4,fr23,fr15,fr6,fr34,fr263,fr486,fr487,fr81,fr127,fr411],[1908338172,636112724,2161389699,201303654,7194,1376206293,335054205,165553266,5803954340,67589103,636244730,1272189448,3816466332,1893960597,6]⟩,⟨[fr368,fr56,fr369,fr1,fr38,fr3,fr4,fr23,fr15,fr5,fr6,fr409,fr276,fr488,fr411],[2074822368,-1898753122,-1898753122,720463233,1722613872,67101218,2990049193,458735431,134214436,636144726,55184422,3797518244,45059402,3166186045,2]⟩,⟨[fr427,fr368,fr56,fr369,fr38,fr3,fr4,fr15,fr5,fr429,fr452,fr126,fr11,fr276,fr411],[9065010124,-2915515350,4532511062,4256588952,9594804522,67101218,11603028878,134214436,636144726,1272307453,7872190650,27592211,261727802,45059402,2]⟩,⟨[fr255,fr484,fr368,fr56,fr369,fr1,fr38,fr3,fr4,fr23,fr15,fr6,fr276,fr127,fr411],[-1908434178,-636244730,-6440277076,636112724,636112724,2161389699,5167841616,201303654,5803961534,1376206293,402643308,165553266,135178206,3166186045,6]⟩,⟨[fr485,fr368,fr56,fr369,fr1,fr38,fr3,fr4,fr23,fr15,fr6,fr258,fr276,fr127,fr411],[-100004,-6440277076,636112724,636112724,2161389699,5167841616,201303654,5803961534,1376206293,402643308,165553266,636144726,135178206,3166186045,6]⟩,⟨[fr368,fr56,fr369,fr1,fr38,fr3,fr4,fr23,fr15,fr6,fr486,fr487,fr276,fr127,fr411],[-6440277076,636112724,636112724,2161389699,5167841616,201303654,5803961534,1376206293,402643308,165553266,636244730,1272189448,135178206,3166186045,6]⟩]
private theorem frk14003:FQ.allOk 14 frc14003=true:=by decide +kernel
@[reducible] private noncomputable def frc16000:List FQ.C:=[⟨[fr0,fr14,fr1,fr3,fr4,fr15,fr5,fr6,fr260,fr261,fr262,fr16,fr263,fr264,fr265,fr266],[3705076498,20181208482,39000,7919334042,74630852658,9789328374,5866708506,2407449570,14176796388,3572669064,2876601354,12506717701,6049375710,7561514557,11496127674,6]⟩,⟨[fr0,fr14,fr1,fr3,fr4,fr15,fr5,fr6,fr261,fr16,fr267,fr268,fr263,fr264,fr265,fr266],[3705076498,20181208482,39000,7919334042,74630852658,9789328374,5866708506,2407449570,3572669064,12506717701,14176796388,2876601354,6049375710,7561514557,11496127674,6]⟩,⟨[fr269,fr14,fr270,fr87,fr2,fr271,fr3,fr4,fr5,fr6,fr260,fr7,fr272,fr273,fr11,fr40,fr266],[-92607269875,114143641240,5279568028,11228015848,49522535556,21436014384,47516004252,131010800268,35200251036,9165129392,85060778328,96384931656,15169824292,17259608124,234000,539466772176,36]⟩,⟨[fr269,fr32,fr14,fr271,fr15,fr5,fr6,fr260,fr16,fr273,fr263,fr11,fr22,fr265,fr274,fr12,fr266],[-97317375938,6879178975,70634502687,12504341724,34262922309,20533479771,1546894520,49618787358,65864233823,10068104739,21172541985,136500,241342362897,33356994884,206745514775,27717669147,21]⟩,⟨[fr269,fr33,fr2,fr271,fr275,fr5,fr260,fr7,fr16,fr34,fr9,fr273,fr11,fr276,fr274,fr12,fr266],[-12448341855,2745357880,78395127628,2381779376,802483190,3911139004,9451197592,116577567360,2874784656,97401063024,10559136056,1917734236,26000,34974112256,2745275872,5279556028,4]⟩,⟨[fr269,fr14,fr33,fr277,fr271,fr275,fr15,fr5,fr260,fr8,fr34,fr273,fr11,fr22,fr274,fr12,fr266],[-16023561881,1437392328,1372678940,17231559292,1190889688,401241595,5279568028,1955569502,4725598796,2619287820,10940360026,958867118,13000,39197563814,40570201750,2639778014,2]⟩,⟨[fr269,fr33,fr2,fr271,fr275,fr3,fr15,fr5,fr260,fr7,fr16,fr34,fr273,fr11,fr276,fr130,fr266],[-12448341855,82008,78395127628,2381779376,802483190,5279556028,10559136056,3911139004,9451197592,113832291488,8365336400,97401063024,1917734236,26000,34974112256,8024831900,4]⟩,⟨[fr269,fr18,fr2,fr271,fr278,fr15,fr5,fr260,fr7,fr16,fr34,fr273,fr11,fr276,fr274,fr12,fr266],[-12448341855,2745357880,78395127628,2381779376,802483190,10559136056,3911139004,9451197592,116577567360,2874784656,100146420904,1917734236,26000,34974112256,2745275872,5279556028,4]⟩,⟨[fr269,fr33,fr2,fr271,fr279,fr15,fr5,fr260,fr7,fr16,fr34,fr273,fr11,fr276,fr274,fr12,fr266],[-12448341855,2745357880,46295800028,2381779376,802483190,10559136056,3911139004,9451197592,68428575960,18924448456,49252071624,1917734236,26000,34974112256,2745275872,5279556028,4]⟩,⟨[fr269,fr18,fr2,fr271,fr280,fr275,fr3,fr15,fr5,fr260,fr7,fr34,fr273,fr11,fr276,fr12,fr266],[-37345025565,16730918824,235185382884,7145338128,418266820,1989182750,8494845184,31677408168,11733417012,28353592776,366592883664,308934107896,5753202708,78000,104922336768,7343822900,12]⟩,⟨[fr269,fr18,fr2,fr271,fr281,fr15,fr5,fr260,fr7,fr16,fr34,fr273,fr11,fr276,fr274,fr12,fr266],[-37345025565,8236073640,138887400084,7145338128,401241595,31677408168,11733417012,28353592776,205285727880,56773345368,164017120412,5753202708,78000,104922336768,210995716,15838668084,12]⟩,⟨[fr269,fr33,fr2,fr271,fr282,fr3,fr15,fr5,fr260,fr7,fr16,fr34,fr273,fr11,fr276,fr12,fr266],[-74690051130,32099819648,309874127768,14290676256,401241595,15627672368,63354816336,23466834024,56707185552,490397783328,82291346000,343661421144,11506405416,156000,209844673536,16049663800,24]⟩,⟨[fr269,fr14,fr270,fr2,fr271,fr275,fr5,fr6,fr260,fr7,fr34,fr105,fr273,fr10,fr11,fr12,fr266],[-3525879367465,5500895225384,163666608868,18916442198108,664516445904,65505400134,1091207782116,153108210884,2636884128168,40017128273000,22618955949516,2880679220024,535047851844,1636275174812,7254000,1472996131812,1116]⟩,⟨[fr269,fr14,fr33,fr2,fr271,fr283,fr5,fr260,fr7,fr16,fr34,fr9,fr273,fr11,fr274,fr12,fr266],[-12448341855,17487056128,2745357880,46295800028,2381779376,802483190,3911139004,9451197592,103402688216,1437392328,66739127752,10559136056,1917734236,26000,2745275872,5279556028,4]⟩,⟨[fr269,fr14,fr18,fr271,fr283,fr5,fr260,fr16,fr8,fr34,fr273,fr263,fr11,fr22,fr274,fr12,fr266],[-12011145931,6040756024,1372678940,1190889688,401241595,1955569502,4725598796,3421468204,5153591976,8891570762,958867118,5279568028,13000,23147900014,24520537950,2639778014,2]⟩,⟨[fr269,fr14,fr271,fr283,fr284,fr3,fr15,fr5,fr260,fr16,fr34,fr273,fr263,fr11,fr40,fr130,fr266],[-62241709275,67270954940,11908896880,4012405699,10251,26397780140,32631354580,19555695020,47255987960,54804661120,82052312920,9588671180,20164325700,130000,231478590100,40124364520,20]⟩,⟨[fr269,fr14,fr33,fr2,fr271,fr278,fr284,fr5,fr260,fr34,fr273,fr263,fr11,fr40,fr274,fr12,fr266],[-62241709275,34639600360,3593950860,65892119380,11908896880,3505774023,506641927,19555695020,47255987960,185428558180,9588671180,52795680280,130000,285552164600,23859217900,26397780140,20]⟩,⟨[fr269,fr14,fr18,fr2,fr271,fr279,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr11,fr274,fr12,fr266],[-12448341855,6927920072,2745357880,46295800028,2381779376,802483190,3911139004,9451197592,82284416104,11996528384,58925349576,1917734236,10559136056,26000,2745275872,5279556028,4]⟩,⟨[fr269,fr14,fr2,fr271,fr280,fr284,fr3,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr11,fr12,fr266],[-124483418550,69279200720,462957180200,23817793760,4012405699,4012426201,52794945220,39111390040,94511975920,795388942080,94623917420,642047210860,19177342360,105591360560,260000,615060,40]⟩,⟨[fr269,fr14,fr18,fr2,fr271,fr281,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr11,fr274,fr12,fr266],[-37345025565,20783760216,8236073640,138887400084,7145338128,401241595,11733417012,28353592776,246853248312,35989585152,184800880628,5753202708,31677408168,78000,210995716,15838668084,12]⟩,⟨[fr269,fr14,fr18,fr2,fr271,fr284,fr282,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr11,fr12,fr266],[-497933674200,277116802880,31675953360,1883504674160,95271175040,3906918092,2349367459,156445560160,378047903680,3276583628400,557999497200,2404522992600,76709369440,422365442240,1040000,211182241120,160]⟩,⟨[fr269,fr14,fr270,fr271,fr285,fr3,fr5,fr6,fr260,fr7,fr34,fr272,fr273,fr10,fr11,fr40,fr266],[-1792674921655,2226756305204,89752656476,364412244528,21835133378,807772072284,598404267612,112136932908,1446033231576,336530168080,536187968572,87254746538,293413338108,1016562537182,3978000,9289801159760,612]⟩,⟨[fr269,fr14,fr33,fr271,fr285,fr15,fr5,fr260,fr16,fr34,fr273,fr263,fr11,fr22,fr274,fr12,fr266],[-16023561881,6040756024,1372678940,1190889688,401241595,2576795988,1955569502,4725598796,3421468204,15543723722,958867118,2702772040,13000,39197563814,24520537950,2639778014,2]⟩,⟨[fr269,fr18,fr2,fr271,fr285,fr3,fr5,fr260,fr7,fr34,fr273,fr263,fr286,fr11,fr287,fr12,fr266],[-37345025565,16730918824,235185382884,7145338128,418266820,8494845184,11733417012,28353592776,366592883664,219420884146,5753202708,52461168384,1989182750,78000,20783760216,7343822900,12]⟩]
private theorem frk16000:FQ.allOk 16 frc16000=true:=by decide +kernel
@[reducible] private noncomputable def frc16001:List FQ.C:=[⟨[fr269,fr2,fr271,fr285,fr3,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr288,fr11,fr287,fr12,fr266],[-124483418550,462957180200,23817793760,4012405699,52794945220,39111390040,94511975920,656830540640,163903118140,472457355115,19177342360,174870561280,4012426201,260000,69279200720,615060,40]⟩,⟨[fr269,fr18,fr289,fr2,fr271,fr3,fr5,fr260,fr7,fr34,fr273,fr263,fr290,fr11,fr287,fr12,fr266],[-37345025565,16730918824,39783655000,155618072884,7145338128,8494845184,11733417012,28353592776,247241918664,121031567246,5753202708,52461168384,2407449570,78000,20783760216,7343822900,12]⟩,⟨[fr269,fr18,fr2,fr271,fr285,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr30,fr11,fr287,fr12,fr266],[-684658802025,4224424760,2550488915860,130997865680,29459549586,215112645220,519815867560,3625241247800,1040844665080,2939573623520,105475382980,961788087040,14677025864,1430000,381035603960,290375581540,220]⟩,⟨[fr269,fr33,fr2,fr271,fr285,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr31,fr11,fr287,fr12,fr266],[-311208546375,68633947000,1226026897500,59544484400,12723566818,97778475100,236279939800,1847978192600,473111211400,1370942200460,47943355900,437176403200,7338512932,650000,173198001800,131988900700,100]⟩,⟨[fr269,fr14,fr33,fr271,fr291,fr5,fr260,fr7,fr34,fr9,fr273,fr11,fr265,fr40,fr274,fr12,fr266],[-37345025565,52461168384,8236073640,7145338128,401241595,11733417012,28353592776,32433264480,73666992056,31677408168,5753202708,78000,4312176984,138887400084,210995716,15838668084,12]⟩,⟨[fr269,fr14,fr33,fr271,fr291,fr15,fr5,fr260,fr16,fr34,fr273,fr263,fr11,fr22,fr274,fr12,fr266],[-72066875586,36244536144,8236073640,7145338128,401241595,15460775928,11733417012,28353592776,20528809224,53138182832,5753202708,16216632240,78000,138887400084,139098395800,15838668084,12]⟩,⟨[fr269,fr14,fr33,fr271,fr291,fr3,fr15,fr5,fr260,fr34,fr273,fr263,fr11,fr265,fr40,fr130,fr266],[-37345025565,36350034002,8025077924,7145338128,401241595,15838668084,15566273786,11733417012,28353592776,74088983488,5753202708,16111134382,78000,20845302798,138887400084,16049663800,12]⟩,⟨[fr269,fr14,fr2,fr271,fr278,fr291,fr5,fr6,fr260,fr34,fr273,fr263,fr11,fr40,fr274,fr12,fr266],[-1629050690175,935269209720,1742287699830,321540215760,86124112617,2843928668,528003765540,10295092050,1275911674920,4701588019960,258894121860,1425483367560,3510000,7849658888130,262258209110,712740063780,540]⟩,⟨[fr269,fr14,fr33,fr2,fr271,fr279,fr5,fr260,fr7,fr16,fr34,fr273,fr263,fr11,fr274,fr12,fr266],[-12448341855,6927920072,2745357880,46295800028,2381779376,802483190,3911139004,9451197592,82284416104,11996528384,56179991696,1917734236,10559136056,26000,2745275872,5279556028,4]⟩,⟨[fr269,fr14,fr18,fr2,fr271,fr280,fr291,fr3,fr15,fr5,fr260,fr34,fr273,fr263,fr11,fr40,fr266],[-136931760405,92018700400,88274052988,11840373974,26199573136,1604966380,1203724785,58075116308,15811579608,43022529044,103963173512,280825938218,21095076596,100338917008,286000,561612081534,44]⟩,⟨[fr269,fr14,fr33,fr271,fr281,fr15,fr5,fr260,fr16,fr34,fr273,fr263,fr11,fr40,fr274,fr12,fr266],[-37345025565,36244536144,8236073640,7145338128,401241595,15460775928,11733417012,28353592776,20528809224,53138182832,5753202708,16216632240,78000,138887400084,210995716,15838668084,12]⟩,⟨[fr269,fr14,fr33,fr271,fr282,fr3,fr15,fr5,fr260,fr16,fr34,fr273,fr263,fr11,fr40,fr12,fr266],[-74690051130,64675236104,32099819648,14290676256,401241595,15627672368,23107715672,23466834024,56707185552,17616109896,98462529480,11506405416,40247100664,156000,309874127768,16049663800,24]⟩,⟨[fr269,fr14,fr18,fr271,fr292,fr3,fr15,fr5,fr260,fr16,fr34,fr273,fr263,fr11,fr40,fr12,fr266],[-74690051130,64675236104,32099819648,14290676256,401241595,15627672368,23107715672,23466834024,56707185552,17616109896,130562349128,11506405416,40247100664,156000,309874127768,16049663800,24]⟩,⟨[fr269,fr14,fr271,fr3,fr4,fr15,fr5,fr6,fr16,fr267,fr268,fr263,fr11,fr265,fr40,fr266],[-4423509955,13454190988,2381779376,5279556028,49753875772,6526270916,3911139004,1604966380,3296776096,9451197592,1917734236,4032865140,26000,7664033116,30246136228,4]⟩,⟨[fr293,fr14,fr270,fr2,fr271,fr3,fr5,fr6,fr260,fr7,fr34,fr272,fr294,fr295,fr10,fr11,fr266],[131010800268,5632383595516,227021425204,25650419612424,921748618512,2043188182836,1513610794548,394100563856,3657613468104,52152062591168,24376168405980,641992814654,742163149332,4244134205161,624125111634,10062000,1548]⟩,⟨[fr293,fr18,fr1,fr33,fr271,fr5,fr6,fr260,fr7,fr294,fr295,fr263,fr287,fr22,fr274,fr12,fr266],[4371767282,907788744,6500,168948072650,595444844,977784751,401241595,2362799398,163128791900,479433559,24855089288,4371764032,1731980018,60022721941,54331065652,1319889007,1]⟩,⟨[fr33,fr2,fr271,fr5,fr260,fr7,fr16,fr34,fr294,fr295,fr263,fr286,fr11,fr287,fr274,fr12,fr266],[2745357880,78395127628,2381779376,3911139004,9451197592,116577567360,2874784656,61289319474,1917734236,12448341855,17487056128,802483190,26000,6927920072,2745275872,5279556028,4]⟩,⟨[fr293,fr2,fr271,fr5,fr260,fr7,fr16,fr34,fr294,fr295,fr263,fr288,fr11,fr287,fr274,fr12,fr266],[2217384320,125983918836,16672455632,27377973028,66158383144,63609163840,240384017152,8460646078,13424139652,91573161625,122409392896,5617382330,182000,48495440504,129347193384,36956892196,28]⟩,⟨[fr18,fr289,fr2,fr271,fr3,fr5,fr260,fr7,fr34,fr294,fr295,fr263,fr290,fr11,fr287,fr12,fr266],[16730918824,39783655000,155618072884,7145338128,8494845184,11733417012,28353592776,247241918664,121031567246,5753202708,37345025565,52461168384,2407449570,78000,20783760216,7343822900,12]⟩,⟨[fr293,fr33,fr271,fr5,fr260,fr7,fr16,fr294,fr295,fr263,fr30,fr11,fr287,fr265,fr274,fr12,fr266],[4475713793,172141557246,7145338128,11733417012,28353592776,91416411318,980207113,5753202708,46296453151,52461168384,2407449570,78000,20783760216,46841710669,172281583723,15838668084,12]⟩,⟨[fr293,fr14,fr33,fr271,fr15,fr5,fr260,fr16,fr294,fr295,fr263,fr31,fr11,fr265,fr274,fr12,fr266],[463297843,26515281441,27694583046,7145338128,5731521225,11733417012,28353592776,4992623063,5753202708,38271621251,25945886943,2407449570,78000,24338845178,152219503973,15838668084,12]⟩,⟨[fr32,fr14,fr270,fr2,fr271,fr3,fr5,fr6,fr260,fr7,fr34,fr272,fr294,fr295,fr10,fr11,fr266],[131010800268,5632383595516,227021425204,25650419612424,921748618512,2043188182836,1513610794548,263089763588,3657613468104,52152062591168,24376168405980,641992814654,742163149332,4244134205161,624125111634,10062000,1548]⟩,⟨[fr14,fr18,fr87,fr2,fr271,fr3,fr5,fr260,fr7,fr34,fr294,fr295,fr263,fr296,fr10,fr11,fr266],[7847013264,96298228824,8624497968,156136396020,7145338128,15838668084,11733417012,28353592776,352164399432,204951797696,5753202708,29320193665,31677408168,1604966380,15449997732,78000,12]⟩,⟨[fr297,fr1,fr271,fr298,fr3,fr4,fr5,fr6,fr260,fr8,fr299,fr20,fr263,fr300,fr25,fr266],[2310443538,6500,595444844,6103756550,1319889007,6334718893,977784751,401241595,2362799398,734019774,479433559,3363534747,2639784014,4197979810,5279556026,1]⟩]
private theorem frk16001:FQ.allOk 16 frc16001=true:=by decide +kernel
@[reducible] private noncomputable def frc16002:List FQ.C:=[⟨[fr297,fr1,fr271,fr298,fr3,fr4,fr5,fr6,fr8,fr267,fr268,fr20,fr263,fr300,fr25,fr266],[2310443538,6500,595444844,6103756550,1319889007,6334718893,977784751,401241595,734019774,2362799398,479433559,3363534747,2639784014,4197979810,5279556026,1]⟩,⟨[fr305,fr1,fr271,fr3,fr4,fr5,fr6,fr260,fr8,fr34,fr306,fr20,fr263,fr307,fr300,fr266],[958867118,13000,1190889688,2639778014,24876950886,1955569502,802483190,4725598796,1468039548,1648401048,12207513100,6727069494,5279568028,610141683,8395959620,2]⟩]
private theorem frk16002:FQ.allOk 16 frc16002=true:=by decide +kernel
@[reducible] private noncomputable def frc17000:List FQ.C:=[⟨[fr308,fr1,fr277,fr309,fr3,fr4,fr23,fr15,fr6,fr261,fr267,fr263,fr310,fr311,fr300,fr25,fr312],[958867118,2440579732,3691872060,1190889688,2639778014,10228871054,2440566732,2282640453,802483190,4725598796,20734979706,2996927575,14648079832,1955569502,7801328918,10559102052,2]⟩,⟨[fr308,fr313,fr1,fr87,fr309,fr3,fr4,fr23,fr15,fr6,fr261,fr7,fr8,fr267,fr314,fr311,fr25,fr312],[9588671180,103491136828,84907272656,103491136828,11908896880,26397780140,145278372032,84907142656,52795680280,8024831900,47255987960,308578317572,135602849204,121370474076,10747415373,19555695020,105591020520,20]⟩,⟨[fr1,fr309,fr3,fr4,fr23,fr15,fr6,fr261,fr7,fr267,fr315,fr316,fr310,fr311,fr276,fr25,fr312],[30246136228,7145338128,15838668084,45770568488,30246058228,31677408168,4814899140,28353592776,40259398984,155615193908,5753202708,1852538249,103491136828,11733417012,104922336768,63354612312,12]⟩,⟨[fr313,fr1,fr87,fr309,fr3,fr4,fr23,fr15,fr6,fr261,fr7,fr8,fr267,fr315,fr316,fr311,fr25,fr312],[103491136828,84907272656,103491136828,11908896880,26397780140,145278372032,84907142656,52795680280,8024831900,47255987960,308578317572,135602849204,121370474076,9588671180,20336086553,19555695020,105591020520,20]⟩,⟨[fr1,fr309,fr4,fr23,fr6,fr261,fr7,fr267,fr9,fr317,fr315,fr316,fr310,fr311,fr48,fr25,fr12,fr312],[30246136228,7145338128,45770568488,30246058228,4814899140,28353592776,40259398984,155615193908,31677408168,15838668084,5753202708,1852538249,103491136828,11733417012,104922336768,63354612312,15838668084,12]⟩,⟨[fr313,fr1,fr309,fr4,fr23,fr6,fr261,fr7,fr267,fr9,fr317,fr315,fr316,fr311,fr48,fr25,fr12,fr312],[103491136828,84907272656,11908896880,145278372032,84907142656,8024831900,47255987960,205087180744,121370474076,52795680280,129888916968,9588671180,20336086553,19555695020,174870561280,105591020520,26397780140,20]⟩,⟨[fr318,fr319,fr1,fr87,fr3,fr4,fr23,fr6,fr261,fr262,fr7,fr315,fr263,fr311,fr320,fr321,fr12,fr312],[-955100559,46508779464,7785025764,13855840144,1982827940,149261705316,24630780612,4814899140,28353592776,7145338128,31654128664,5753202708,31677408168,11733417012,51367079748,16845832848,13855840144,12]⟩,⟨[fr319,fr33,fr87,fr309,fr3,fr4,fr6,fr261,fr315,fr263,fr322,fr311,fr11,fr320,fr25,fr323,fr12,fr312],[21877920852,66869305784,13855840144,7145338128,1982827940,306869341784,4814899140,28353592776,5753202708,31677408168,13270529865,11733417012,78000,51367079748,41476691460,90738408684,13855840144,12]⟩,⟨[fr335,fr324,fr1,fr336,fr3,fr4,fr5,fr6,fr261,fr337,fr263,fr326,fr338,fr333,fr264,fr265,fr312],[78875620950,-6086230317,97500,51959400540,19798335105,134617731105,14666771265,6018623925,35441990970,35104099643,39596760210,7674460781,8931672660,7191503385,15066556002,27233864850,15]⟩,⟨[fr318,fr56,fr1,fr87,fr348,fr349,fr3,fr23,fr5,fr6,fr261,fr262,fr7,fr267,fr315,fr263,fr25,fr312],[124339744789,-473590955944,57866832752,96990881008,194640906332,376600074936,110870676588,811066436624,82133919084,33704293980,198475149432,50017366896,1269782490264,505478434568,40272418956,221741857176,66882211248,84]⟩,⟨[fr350,fr56,fr87,fr349,fr309,fr3,fr23,fr15,fr5,fr6,fr261,fr7,fr267,fr351,fr352,fr276,fr25,fr312],[5576494795,-29753892272,9753882772,20000009500,2381779376,5279556028,39999993000,10559136056,3911139004,1604966380,9451197592,62845538796,38474285624,1917734236,15092774844,5712463940,1118194604,4]⟩,⟨[fr350,fr335,fr56,fr353,fr1,fr309,fr4,fr23,fr15,fr5,fr6,fr261,fr7,fr351,fr276,fr25,fr12,fr312],[-262413255,31592610976,5279556028,43296305656,8322193400,2381779376,55033457800,8322167400,10559136056,3911139004,1604966380,9451197592,6380391624,1917734236,34974112256,21118204104,5279556028,4]⟩,⟨[fr350,fr56,fr1,fr309,fr4,fr23,fr5,fr6,fr261,fr7,fr267,fr9,fr317,fr351,fr48,fr25,fr12,fr312],[20336086553,-103491136828,84907272656,11908896880,145278372032,84907142656,19555695020,8024831900,47255987960,205087180744,101814779056,52795680280,129888916968,9588671180,174870561280,105591020520,26397780140,20]⟩,⟨[fr354,fr56,fr87,fr349,fr3,fr4,fr23,fr15,fr5,fr6,fr261,fr262,fr7,fr267,fr355,fr276,fr25,fr312],[20336086553,-103491136828,18583864172,84907272656,26397780140,60371099376,169814415312,52795680280,19555695020,8024831900,47255987960,11908896880,223671044916,101814779056,9588671180,119118968764,20683747864,20]⟩,⟨[fr354,fr56,fr1,fr4,fr23,fr5,fr6,fr261,fr262,fr7,fr267,fr9,fr317,fr355,fr48,fr25,fr12,fr312],[20336086553,-103491136828,84907272656,145278372032,84907142656,19555695020,8024831900,47255987960,11908896880,205087180744,101814779056,52795680280,129888916968,9588671180,174870561280,105591020520,26397780140,20]⟩,⟨[fr359,fr335,fr201,fr360,fr33,fr309,fr3,fr15,fr5,fr6,fr261,fr361,fr11,fr276,fr25,fr362,fr312],[-4423509955,21033498920,106908393976,54661136428,26908381976,2381779376,5279556028,10559136056,3911139004,1604966380,9451197592,1917734236,26000,34974112256,21118204104,30246136228,4]⟩,⟨[fr359,fr335,fr56,fr366,fr1,fr309,fr4,fr23,fr5,fr6,fr261,fr7,fr9,fr361,fr367,fr276,fr12,fr312],[-262413255,31592610976,5279556028,22178101552,8322193400,2381779376,55033457800,8322167400,3911139004,1604966380,9451197592,6380391624,10559136056,1917734236,21118204104,34974112256,5279556028,4]⟩,⟨[fr359,fr335,fr56,fr366,fr309,fr3,fr4,fr15,fr5,fr6,fr261,fr361,fr367,fr11,fr81,fr276,fr130,fr312],[-4423509955,81525771376,30246136228,63789068552,2381779376,5279556028,80000012000,10559136056,3911139004,1604966380,9451197592,1917734236,21118204104,26000,26908381976,34974112256,30246136228,4]⟩,⟨[fr359,fr368,fr56,fr369,fr1,fr309,fr3,fr4,fr23,fr15,fr5,fr6,fr261,fr267,fr361,fr276,fr25,fr312],[20336086553,-205087180744,-103491136828,-103491136828,84907272656,11908896880,26397780140,145278372032,84907142656,52795680280,19555695020,8024831900,47255987960,101814779056,9588671180,174870561280,105591020520,20]⟩,⟨[fr359,fr56,fr1,fr309,fr23,fr15,fr5,fr6,fr261,fr7,fr267,fr131,fr361,fr371,fr372,fr276,fr25,fr312],[26729489135,-149261705316,80000038000,7145338128,79999960000,31677408168,11733417012,4814899140,28353592776,239275006072,235422913872,149261705316,5753202708,15838668084,145278372032,104922336768,63354612312,12]⟩,⟨[fr359,fr335,fr56,fr373,fr1,fr309,fr4,fr23,fr15,fr5,fr6,fr261,fr361,fr371,fr132,fr276,fr25,fr312],[-10332235913,185686292568,40259398984,185905027708,23570627724,11908896880,248769508860,23570497724,52795680280,19555695020,8024831900,47255987960,9588671180,26397780140,40259398984,174870561280,25072222552,20]⟩,⟨[fr359,fr56,fr1,fr309,fr4,fr23,fr15,fr5,fr6,fr261,fr7,fr267,fr361,fr374,fr276,fr25,fr12,fr312],[43033892401,-124609360940,94914804712,2381779376,55033457800,94914778712,10559136056,3911139004,1604966380,9451197592,222861919904,228185222960,1917734236,129888916968,34974112256,280896038040,5279556028,4]⟩,⟨[fr359,fr56,fr1,fr309,fr4,fr23,fr5,fr6,fr261,fr7,fr267,fr9,fr317,fr361,fr48,fr25,fr12,fr312],[20336086553,-103491136828,84907272656,11908896880,145278372032,84907142656,19555695020,8024831900,47255987960,205087180744,101814779056,52795680280,129888916968,9588671180,174870561280,105591020520,26397780140,20]⟩,⟨[fr375,fr335,fr56,fr74,fr87,fr3,fr4,fr5,fr6,fr261,fr262,fr8,fr361,fr263,fr11,fr25,fr127,fr312],[-92893709055,523339381712,546963569532,253072808668,212254856472,110870676588,832576534740,82133919084,33704293980,198475149432,50017366896,345791926392,40272418956,221741857176,546000,190409477516,88205291256,84]⟩]
private theorem frk17000:FQ.allOk 17 frc17000=true:=by decide +kernel
@[reducible] private noncomputable def frc17001:List FQ.C:=[⟨[fr335,fr56,fr74,fr32,fr270,fr38,fr87,fr309,fr3,fr5,fr6,fr261,fr315,fr376,fr11,fr81,fr12,fr312],[89497850440848,103967077160124,37417762443900,565320115362,871128724620,10978193087922,14408423151320,3536942373360,6638891460298,5808041420940,946926234318,14035028424120,2847835340460,16410839760099,38610000,14572330995118,1201249241282,5940]⟩,⟨[fr335,fr56,fr33,fr309,fr125,fr3,fr5,fr261,fr7,fr315,fr263,fr376,fr132,fr126,fr11,fr287,fr127,fr312],[609480237648,210089373684,15112267684,21436014384,28555978744,47516004252,35200251036,85060778328,734862394476,17259608124,157383505152,112035076695,109309907840,7222348710,234000,62351280648,213153914184,36]⟩,⟨[fr335,fr56,fr74,fr309,fr3,fr5,fr261,fr128,fr315,fr263,fr376,fr129,fr11,fr287,fr81,fr25,fr12,fr312],[203160079216,235185382884,82577795828,7145338128,4312176984,11733417012,28353592776,6274125312,5753202708,52461168384,37345025565,2407449570,78000,20783760216,135148262640,95897175220,11526491100,12]⟩,⟨[fr335,fr56,fr74,fr38,fr309,fr5,fr261,fr7,fr34,fr315,fr263,fr376,fr377,fr254,fr11,fr287,fr12,fr312],[110519129872,145468567484,50362876004,104792909992,2381779376,3911139004,9451197592,77884528016,7574865564,1917734236,17487056128,20473173755,18924448456,1604966380,26000,6927920072,5279556028,4]⟩,⟨[fr335,fr368,fr56,fr369,fr32,fr33,fr309,fr3,fr15,fr5,fr261,fr315,fr376,fr11,fr276,fr25,fr127,fr312],[126121692976,-413569692692,31510598108,26695698968,4814899140,26268437596,7145338128,15838668084,31677408168,11733417012,28353592776,5753202708,22900328145,78000,104922336768,58539713172,117006600256,12]⟩,⟨[fr335,fr56,fr74,fr32,fr270,fr33,fr38,fr87,fr309,fr3,fr5,fr261,fr7,fr315,fr378,fr11,fr12,fr312],[1810879944368,2096912581308,737712422272,27495388176,15838704084,631284156212,274209820060,261971330024,64308043152,103490276836,105600753108,255182334984,440938992944,51778824372,332812585977,702000,39057735920,108]⟩,⟨[fr335,fr56,fr33,fr309,fr125,fr3,fr5,fr261,fr7,fr315,fr263,fr378,fr132,fr126,fr11,fr287,fr127,fr312],[609480237648,210089373684,15112267684,21436014384,28555978744,47516004252,35200251036,85060778328,734862394476,17259608124,157383505152,112035076695,109309907840,7222348710,234000,62351280648,213153914184,36]⟩,⟨[fr335,fr56,fr74,fr33,fr309,fr5,fr261,fr315,fr263,fr85,fr378,fr129,fr11,fr287,fr25,fr127,fr12,fr312],[203160079216,97350057192,35195294936,8236073640,7145338128,11733417012,28353592776,5753202708,52461168384,21535161954,37345025565,2407449570,78000,20783760216,81386976268,30159515922,15838668084,12]⟩,⟨[fr335,fr56,fr74,fr38,fr309,fr5,fr261,fr7,fr34,fr315,fr263,fr378,fr377,fr254,fr11,fr287,fr12,fr312],[110519129872,145468567484,50362876004,104792909992,2381779376,3911139004,9451197592,77884528016,7574865564,1917734236,17487056128,20473173755,18924448456,1604966380,26000,6927920072,5279556028,4]⟩,⟨[fr255,fr379,fr56,fr1,fr87,fr349,fr309,fr3,fr4,fr23,fr6,fr261,fr7,fr355,fr263,fr380,fr25,fr312],[-58667085060,-364111422228,-310473410484,13527608204,69279200720,241194209764,35726690640,79193340420,194640906332,495915637732,24074495700,141767963880,684540742952,28766013540,158387040840,61008259659,75578851796,60]⟩,⟨[fr381,fr255,fr379,fr56,fr1,fr87,fr349,fr3,fr4,fr23,fr6,fr261,fr262,fr7,fr355,fr263,fr25,fr312],[61008259659,-58667085060,-364111422228,-310473410484,13527608204,69279200720,241194209764,79193340420,194640906332,495915637732,24074495700,141767963880,35726690640,684540742952,28766013540,158387040840,75578851796,60]⟩,⟨[fr255,fr379,fr56,fr87,fr309,fr3,fr6,fr261,fr7,fr272,fr355,fr382,fr263,fr11,fr383,fr25,fr127,fr312],[-11733417012,-247156174884,-149261627316,13855840144,7145338128,15838668084,4814899140,28353592776,893130838216,135405787172,5753202708,13270529865,31677408168,78000,465278290032,63354612312,240000036000,12]⟩,⟨[fr255,fr379,fr56,fr74,fr384,fr87,fr309,fr4,fr6,fr261,fr355,fr382,fr263,fr11,fr81,fr25,fr12,fr312],[-35200251036,343509368372,272215226052,88755580744,231631969440,41567520432,21436014384,453733365768,14444697420,85060778328,17259608124,39811589595,95032224504,234000,200607917352,101308256192,47516004252,36]⟩,⟨[fr255,fr379,fr368,fr56,fr369,fr309,fr3,fr4,fr15,fr6,fr261,fr355,fr382,fr11,fr276,fr25,fr127,fr312],[-11733417012,63029351804,-258903944696,5831136028,5831136028,7145338128,15838668084,155092763344,31677408168,4814899140,28353592776,5753202708,13270529865,78000,104922336768,63354612312,84907272656,12]⟩,⟨[fr385,fr56,fr1,fr87,fr349,fr309,fr3,fr4,fr23,fr6,fr261,fr7,fr355,fr258,fr263,fr386,fr25,fr312],[-344555727208,-310473410484,13527608204,69279200720,241194209764,35726690640,79193340420,194640906332,495915637732,24074495700,141767963880,684540742952,28766013540,19555695020,158387040840,61008259659,75578851796,60]⟩,⟨[fr390,fr385,fr56,fr74,fr3,fr4,fr15,fr6,fr261,fr262,fr7,fr355,fr391,fr258,fr11,fr276,fr127,fr312],[-13270529865,95702228950,60636015297,20212005099,15838668084,149261627316,31677408168,4814899140,28353592776,7145338128,39684427620,5753202708,43142607213,3911139004,78000,104922336768,30102393387,12]⟩,⟨[fr390,fr385,fr56,fr1,fr4,fr23,fr6,fr261,fr262,fr7,fr9,fr317,fr355,fr258,fr48,fr25,fr12,fr312],[61008259659,-344555727208,-310473410484,254721817968,435835116096,254721427968,24074495700,141767963880,35726690640,615261542232,158387040840,389666750904,28766013540,19555695020,524611683840,316773061560,79193340420,60]⟩,⟨[fr385,fr56,fr74,fr32,fr87,fr309,fr3,fr6,fr261,fr8,fr355,fr392,fr258,fr263,fr11,fr25,fr127,fr312],[14012898370824,16050204052488,6498073753922,416288267370,3860305476648,1021783352304,2264929536012,272242309650,4054563766968,5636761008168,822707987244,2730262305435,559292877572,4529869368024,11154000,2145347539324,1920847597764,1716]⟩,⟨[fr56,fr74,fr87,fr349,fr309,fr3,fr4,fr23,fr6,fr261,fr7,fr272,fr355,fr263,fr393,fr311,fr25,fr312],[11115229494,20336086553,13855840144,26541059730,7145338128,15838668084,72827615421,53082041460,4814899140,28353592776,39294933136,9496130291,5753202708,31677408168,7746807476,3986609536,16477466029,12]⟩]
private theorem frk17001:FQ.allOk 17 frc17001=true:=by decide +kernel
@[reducible] private noncomputable def frc18000:List FQ.C:=[⟨[fr324,fr1,fr87,fr3,fr4,fr5,fr6,fr261,fr262,fr7,fr272,fr267,fr325,fr263,fr326,fr327,fr328,fr25,fr312],[-265409817300,390000,69279200720,79193340420,435835116096,58667085060,24074495700,141767963880,35726690640,684540742952,241194209764,305444337168,28766013540,158387040840,254721427968,77618352621,77618352621,316773061560,60]⟩,⟨[fr324,fr1,fr87,fr3,fr4,fr5,fr6,fr261,fr262,fr7,fr267,fr325,fr263,fr326,fr329,fr328,fr25,fr12,fr312],[-26540981730,39000,6927920072,991413970,22885284244,5866708506,2407449570,14176796388,3572669064,27057619564,71940888448,2876601354,15838704084,15123029114,25872784207,25872784207,31677306156,6927920072,6]⟩,⟨[fr324,fr1,fr87,fr3,fr4,fr5,fr6,fr261,fr7,fr272,fr267,fr330,fr331,fr263,fr326,fr327,fr332,fr25,fr312],[-265409817300,390000,69279200720,79193340420,435835116096,58667085060,24074495700,141767963880,684540742952,241194209764,305444337168,28766013540,35726690640,158387040840,254721427968,77618352621,77618352621,316773061560,60]⟩,⟨[fr324,fr1,fr87,fr3,fr4,fr5,fr6,fr261,fr7,fr267,fr330,fr331,fr263,fr326,fr329,fr332,fr25,fr12,fr312],[-26540981730,39000,6927920072,991413970,22885284244,5866708506,2407449570,14176796388,27057619564,71940888448,2876601354,3572669064,15838704084,15123029114,25872784207,25872784207,31677306156,6927920072,6]⟩,⟨[fr324,fr1,fr87,fr3,fr4,fr5,fr6,fr261,fr7,fr272,fr267,fr331,fr263,fr326,fr327,fr333,fr334,fr25,fr312],[-265409817300,390000,69279200720,79193340420,435835116096,58667085060,24074495700,141767963880,684540742952,241194209764,305444337168,35726690640,158387040840,254721427968,77618352621,28766013540,77618352621,316773061560,60]⟩,⟨[fr324,fr1,fr87,fr3,fr4,fr5,fr6,fr261,fr7,fr267,fr331,fr263,fr326,fr333,fr329,fr334,fr25,fr12,fr312],[-26540981730,39000,6927920072,991413970,22885284244,5866708506,2407449570,14176796388,27057619564,71940888448,3572669064,15838704084,15123029114,2876601354,25872784207,25872784207,31677306156,6927920072,6]⟩,⟨[fr324,fr339,fr1,fr87,fr3,fr4,fr6,fr261,fr262,fr7,fr272,fr340,fr263,fr326,fr327,fr311,fr341,fr25,fr312],[-265409817300,28766013540,390000,69279200720,79193340420,435835116096,24074495700,141767963880,15640365099,684540742952,241194209764,364111422228,158387040840,254721427968,77618352621,58667085060,20086325541,316773061560,60]⟩,⟨[fr324,fr339,fr336,fr3,fr4,fr6,fr261,fr7,fr8,fr340,fr263,fr326,fr329,fr264,fr311,fr341,fr11,fr312],[-10437492437,1438300677,15838653078,3959667021,12150881979,1203724785,7088398194,4398774890,5446772970,5809973607,7919352042,6145015343,4662935886,708259357,2933354253,1786334532,19500,3]⟩]
private theorem frk18000:FQ.allOk 18 frc18000=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
end
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cashE128x68pef07a3e363:EvenRules53 128 ⟨2145700782,1851418987,-1743609316,649794923,788927103,-1345825938,-857452777,11046815,276199528,2101297888,24544047,12968664,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 0 d0x0 h.so erz yn h.q.hi h.q.hc h.pay.pos h.q.hv.1 un d1x0 az h.bi ay ζ
   ·rcases step53 w (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 1 d0x0 ezr yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr un h.bi d2x0 ζ
    ·rcases splitGap53 h.q.hp (by decide) (0) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 2 ez d2x0 h.so erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un kz d3x0 d1x1 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 3 h.so erz h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d3x0 d1x1 h.q.he.2 ay ζ
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 4 d0x0 d1x1 erz h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un az d2x0 h.bi ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 5 d0x0 h.so d1x1 h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d2x0 ya h.q.he.2 ζ
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 4 d0x0 d1x1 erz h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un az d2x0 h.bi ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 6 d0x0 h.so erz h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d2x0 h.bi h.q.he.2 ζ
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 7 ez d1x1 erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un az d2x0 h.bi h.q.he.2 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 8 h.so d1x1 erz h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d2x0 ya h.bi h.q.he.2 ζ
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 9 d0x0 d1x1 erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un az d1x3 d2x0 h.bi ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 5 d0x0 h.so d1x1 h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 un d2x0 ya h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 10 d0x0 ez h.so d1x1 erz h.pay.pole.1 h.q.hc h.q.hv.1 un d1x3 h.bi h.q.he.2 ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 11 h.pay.floor h.so h.q.hv.2 erz h.pay.pole.1 h.q.hc h.q.hv.1 un h.q.he.1 d0x0 az h.bi ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 12 h.so yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos un d0x0 kz h.q.hK h.bi h.q.he.2 ζ
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 0 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hr un h.q.he.1 hg hw ζ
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
  ·rcases step53 r (102) with d1x0|d1x0
   ·rcases splitGap53 h.q.hp (by decide) (50) with d2x0|d2x0
    ·exact False.elim (FQ.f9 frk9000 0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d0x0 d2x0 h.q.he.2)
    ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 0 high.eq h.so ie h.b0 h.q.hv.1 h.q.ha hg d2x0 d0x0 d1x0)
   ·rcases splitGap53 h.q.hp (by decide) (51) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 1 d1x0 h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.hv.1 un hg d0x0 cm d2x0 ζ
    ·rcases step53 w (154) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 2 high.eq h.so ie h.q.hi h.b0 h.pay.pole.1 h.pay.pos un h.q.he.1 hg d2x0 cm d3x0 ay ζ
     ·rcases step53 k (77) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 3 high.eq d3x0 h.so ie h.b0 h.pay.pole.1 h.pay.pos h.q.hv.1 un hg d2x0 cm d4x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 4 high.eq d3x0 d4x0 h.so ie h.q.hi h.pay.pole.1 h.pay.pos un hg d0x0 cm h.bi ay ζ
  ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
   ·rcases h.mains60 high.toHigh53 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
    ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
     ·exact False.elim (FQ.f1 frk1000 0 d2x0 d3x0)
     ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·rcases splitGap53 h.modT (by decide) (42) with d7x0|d7x0
         ·rcases step53 p (146) with d8x0|d8x0
          ·exact False.elim (FQ.f11 frk11000 1 d1x0 high.eq lm ie h.q.hv.1 un h.q.he.1 d0x0 d3x1 d6x0 d7x0 d8x0)
          ·rcases step53 k (106) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 5 d1x0 high.eq lm ie h.q.hc h.q.hv.1 un d0x0 d3x1 d7x0 d5x0 h.bi d9x0 ay ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 6 d1x0 high.eq lm d9x0 h.q.hi h.q.hc un h.q.he.1 d3x1 d7x0 d6x0 h.bi d4x0 ay ζ
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 7 d1x0 high.eq lm h.pay.floor ie h.q.hc h.q.hv.1 un d0x0 d3x1 d5x0 h.bi d8x0 ay ζ
          ·rcases step53 T (173) with d9x0|d9x0
           ·rcases step53 w (171) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 8 d1x0 high.eq lm d8x0 yn h.q.hi h.q.hc un h.q.he.1 d3x1 h.bi d9x0 d4x0 d10x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 9 d1x0 high.eq lm d8x0 d10x0 h.q.hc un high.w5 d3x1 d6x0 h.bi d9x0 d4x0 ay ζ
           ·rcases splitGap53 h.modT (by decide) (43) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 10 d1x0 high.eq lm d8x0 d9x0 av h.q.hi h.q.hc d3x1 d10x0 d6x0 h.bi d4x0 ay ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 11 d1x0 high.eq lm h.pay.floor d8x0 h.q.hi h.q.hc un h.q.he.1 d10x0 d6x0 h.bi d4x0 ay ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 12 d1x0 high.eq h.pay.floor h.q.hi h.q.hc un h.q.he.1 d0x0 d6x0 d3x1 d5x0 h.bi d4x0 ay ζ
       ·rcases splitGap53 h.q.hp (by decide) (43) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 13 d1x0 lm h.pay.floor ie h.q.hc un d0x0 d5x0 high.w5 d3x1 d6x0 ya h.bi d4x0 ζ
        ·rcases step53 T (168) with d7x0|d7x0
         ·rcases step53 k (106) with d8x0|d8x0
          ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 d6x0 high.w5 d8x0)
          ·rcases splitGap53 h.q.hp (by decide) (44) with d9x0|d9x0
           ·rcases step53 w (173) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 14 d1x0 high.eq d8x0 h.q.hi h.q.hc un h.q.he.1 d5x0 d6x0 d3x1 h.bi d7x0 d4x0 d10x0 ζ
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 15 d1x0 high.eq d8x0 d10x0 ie h.q.hc un high.w5 d3x1 d9x0 h.bi d7x0 d4x0 ay ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 16 d1x0 high.eq h.q.hi h.q.hc un h.q.he.1 d0x0 d9x0 high.w5 d3x1 h.bi d7x0 d4x0 ay ζ
         ·rcases splitGap53 h.modT (by decide) (42) with d8x0|d8x0
          ·rcases h.uCases with d9x0|⟨d9x0,d9x1,d9x2,d9x3,d9x4⟩
           ·exact False.elim (FQ.f2 frk2000 0 d7x0 d8x0 d9x0)
           ·rcases step53 k (106) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 d6x0 high.w5 d10x0)
            ·rcases splitGap53 h.q.hp (by decide) (44) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 17 d1x0 high.eq d10x0 h.q.hi h.q.hc h.q.he.1 d9x0 high.w5 d3x1 d8x0 d11x0 h.bi d4x0 ay ζ
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 18 d1x0 high.eq h.q.hi h.q.hc h.q.he.1 d9x0 d0x0 d11x0 high.w5 d3x1 d8x0 h.bi d4x0 ay ζ
          ·rcases step53 p (132) with d9x0|d9x0
           ·rcases step53 a (5) with d10x0|d10x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 19 d1x0 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un d0x0 d5x0 d6x0 d3x1 h.bi d9x0 d10x0 ζ
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d11x0|d11x0
             ·exact False.elim (FQ.f2 frk2000 1 d10x0 d11x0 ay)
             ·rcases step53 r (88) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 3 high.eq d10x0 ie h.q.hv.1 hg d6x0 high.w5 d12x0)
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 20 d1x0 high.eq h.pay.floor d12x0 ie h.q.hc un d0x0 high.w5 d3x1 d13x0 h.bi d4x0 ay ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 21 d1x0 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un d0x0 d13x0 d8x0 high.w5 h.bi d9x0 ay ζ
           ·rcases step53 k (106) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 2 d1x0 h.q.hv.2 ie h.q.hv.1 d0x0 d6x0 high.w5 d10x0)
            ·rcases step53 p (134) with d11x0|d11x0
             ·rcases step53 a (5) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 22 d1x0 high.eq h.pay.floor ie h.q.hc h.q.hv.1 un d0x0 d5x0 d6x0 d3x1 h.bi d11x0 d12x0 ζ
              ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with d13x0|d13x0
               ·exact False.elim (FQ.f2 frk2000 1 d12x0 d13x0 ay)
               ·rcases step53 w (173) with d14x0|d14x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14000 23 high.eq h.pay.floor d12x0 ie h.q.hc un hg d0x0 d13x0 d3x1 h.bi d11x0 d4x0 d14x0 ζ
                ·rcases splitGap53 h.q.hp (by decide) (44) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 0 d1x0 high.eq d10x0 d9x0 d14x0 ie h.q.hc un d13x0 high.w5 d3x1 d15x0 h.bi d4x0 ζ
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 1 d1x0 high.eq h.pay.floor ie h.q.hc un h.q.he.1 d0x0 d15x0 d8x0 high.w5 h.bi d4x0 ay ζ
             ·rcases step53 w (173) with d12x0|d12x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 2 d10x0 d11x0 h.q.hi h.q.hc un h.q.he.1 hg d5x0 d6x0 d8x0 h.bi d4x0 d12x0 ζ
              ·rcases splitGap53 h.q.hp (by decide) (44) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 3 d1x0 high.eq d10x0 d11x0 d12x0 ie h.q.hc un high.w5 d3x1 d13x0 h.bi d4x0 ay ζ
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 4 d1x0 high.eq d11x0 h.q.hi h.q.hc un h.q.he.1 d0x0 d13x0 d8x0 high.w5 h.bi d4x0 ay ζ
      ·exact False.elim (FQ.f1 frk1000 0 d2x0 d4x4)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 5 d1x0 high.eq ie d2x1 yn h.q.hi h.pay.pole.1 h.q.hc un d0x0 d2x3 h.bi high.w2 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases h.highCash64 high.toHigh53 with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
      ·exact False.elim (FQ.f1 frk1000 0 d4x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 6 d1x0 high.eq lm yn h.q.hi h.pay.pole.1 h.q.hc un d2x1 d0x0 d2x3 h.bi d3x0 d4x0 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 7 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d2x1 d4x1 d0x0 d4x2 d4x3 h.bi d3x0 ay ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (17) with d5x0|d5x0
       ·rcases step53 k (110) with d6x0|d6x0
        ·rcases step53 a (31) with d7x0|d7x0
         ·rcases step53 r (102) with d8x0|d8x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (14) with d9x0|d9x0
           ·rcases splitGap53 h.q.hp (by decide) (50) with d10x0|d10x0
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (13) with d11x0|d11x0
             ·rcases step53 k (109) with d12x0|d12x0
              ·rcases splitGap53 h.q.hp (by decide) (48) with d13x0|d13x0
               ·rcases step53 a (20) with d14x0|d14x0
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (9) with d15x0|d15x0
                 ·rcases splitGap53 h.q.hp (by decide) (47) with d16x0|d16x0
                  ·rcases step53 k (108) with d17x0|d17x0
                   ·rcases step53 a (13) with d18x0|d18x0
                    ·rcases step53 r (92) with d19x0|d19x0
                     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (5) with d20x0|d20x0
                      ·rcases splitGap53 h.q.hp (by decide) (45) with d21x0|d21x0
                       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 8 d1x0 high.eq h.q.hi h.pay.pole.1 h.q.hc un d2x1 d0x0 high.w5 d4x3 d21x0 h.bi d3x0 ay ζ
                       ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 4 high.eq d1x0 h.q.hi d2x1 d0x0 d21x0 d20x0 d3x0 d17x0 ay)
                      ·rcases step53 p (311) with d21x0|d21x0
                       ·rcases splitGap53 h.q.hp (by decide) (45) with d22x0|d22x0
                        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 5 high.eq hg d2x1 d20x0 high.w5 d22x0 ya d3x0 h.q.he.2)
                        ·exact False.elim (FQ.f4 frk4000 0 h.q.hi d2x1 d22x0 d3x0 d19x0)
                       ·rcases splitGap53 h.q.hp (by decide) (45) with d22x0|d22x0
                        ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 5 high.eq hg d2x1 d20x0 high.w5 d22x0 ya d3x0 h.q.he.2)
                        ·exact False.elim (FQ.f4 frk4000 0 h.q.hi d2x1 d22x0 d3x0 d19x0)
                     ·exact False.elim (FQ.f5 frk5000 0 high.eq d1x0 d19x0 d0x0 d17x0 d18x0)
                    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d19x0|d19x0
                     ·exact False.elim (FQ.f2 frk2000 2 d18x0 d19x0 ay)
                     ·rcases step53 r (93) with d20x0|d20x0
                      ·rcases step53 e (0) with d21x0|d21x0
                       ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d2x1 d3x0 d21x0)
                       ·rcases step53 b (0) with d22x0|d22x0
                        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 9 d1x0 high.eq d21x0 h.pay.pole.1 h.q.hc un d2x1 d0x0 d19x0 high.w5 d4x3 d22x0 d3x0 d20x0 ζ
                        ·exact False.elim (FQ.f4 frk4000 1 d22x0 d2x1 h.bi d3x0 h.q.he.2)
                      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (7) with d21x0|d21x0
                       ·exact False.elim (FQ.f6 frk6000 0 high.eq d1x0 d20x0 d0x0 d21x0 d17x0 ay)
                       ·rcases step53 r (94) with d22x0|d22x0
                        ·rcases splitGap53 h.q.hp (by decide) (46) with d23x0|d23x0
                         ·exact False.elim (FQ.f2 frk2000 3 d20x0 d23x0 h.q.he.2)
                         ·exact False.elim (FQ.f4 frk4000 2 h.q.hi d2x1 d23x0 d3x0 d22x0)
                        ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 6 d1x0 d22x0 d2x1 d0x0 high.w5 d3x0 d17x0 h.q.he.2)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 10 d1x0 high.eq d17x0 h.q.hi h.pay.pole.1 h.q.hc un d2x1 high.w5 d4x3 d16x0 h.bi d3x0 ay ζ
                  ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 7 high.eq d1x0 h.q.hi d2x1 d0x0 d16x0 d15x0 d3x0 d12x0 ay)
                 ·rcases step53 r (96) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 8 high.eq hg d2x1 d15x0 high.w5 ya d3x0 d16x0 h.q.he.2)
                  ·exact False.elim (FQ.f5 frk5000 1 high.eq d1x0 d16x0 d0x0 d12x0 d14x0)
                ·rcases step53 k (108) with d15x0|d15x0
                 ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 9 high.eq d1x0 d14x0 d2x1 d0x0 high.w5 d3x0 d15x0 h.q.he.2)
                 ·rcases step53 p (244) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 11 d1x0 high.eq d15x0 h.pay.pole.1 h.q.hc un high.w5 d4x3 d13x0 h.bi d16x0 d3x0 h.q.he.2 ay ζ
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 12 high.eq d15x0 d14x0 d16x0 h.q.hi h.pay.pole.1 h.q.hc un hg high.w5 d13x0 h.bi d3x0 ay ζ
               ·rcases step53 p (208) with d14x0|d14x0
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 10 high.eq d1x0 d2x1 d0x0 high.w5 d4x3 d16x0 d3x0 d12x0 d14x0)
                  ·exact False.elim (FQ.f3 frk3000 1 d16x0 d2x1 d3x0 h.q.he.2)
                 ·exact False.elim (FQ.f4 frk4000 1 d15x0 d2x1 h.bi d3x0 h.q.he.2)
                ·rcases step53 b (0) with d15x0|d15x0
                 ·rcases step53 i (0) with d16x0|d16x0
                  ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 11 d1x0 d2x1 d0x0 d13x0 high.w5 d16x0 d3x0 d12x0)
                  ·exact False.elim (FQ.f3 frk3000 1 d16x0 d2x1 d3x0 h.q.he.2)
                 ·exact False.elim (FQ.f4 frk4000 1 d15x0 d2x1 h.bi d3x0 h.q.he.2)
              ·rcases step53 e (0) with d13x0|d13x0
               ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d2x1 d3x0 d13x0)
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 13 d1x0 high.eq d13x0 d12x0 h.q.hi h.pay.pole.1 h.q.hc un high.w5 d4x3 d11x0 h.bi d3x0 ay ζ
             ·rcases step53 k (109) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 12 high.eq d1x0 d2x1 d0x0 d11x0 high.w5 ya d3x0 d12x0 h.q.he.2)
              ·rcases step53 w (183) with d13x0|d13x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 14 high.eq d12x0 h.q.hi h.pay.pole.1 h.q.hc un hg d11x0 d4x3 d10x0 ya h.bi d3x0 d13x0 ζ
               ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 13 d1x0 d13x0 d2x1 high.w5 d10x0 d3x0 h.q.he.2)
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 14 high.eq d1x0 h.q.hi d2x1 d0x0 d10x0 d9x0 d3x0 d6x0 ay)
           ·rcases step53 p (181) with d10x0|d10x0
            ·rcases splitGap53 h.q.hp (by decide) (50) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 15 high.eq hg d2x1 d9x0 high.w5 d11x0 ya d3x0 h.q.he.2)
             ·exact False.elim (FQ.f4 frk4000 3 h.q.hi d2x1 d11x0 d3x0 d8x0)
            ·rcases splitGap53 h.q.hp (by decide) (50) with d11x0|d11x0
             ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 15 high.eq hg d2x1 d9x0 high.w5 d11x0 ya d3x0 h.q.he.2)
             ·exact False.elim (FQ.f4 frk4000 3 h.q.hi d2x1 d11x0 d3x0 d8x0)
          ·exact False.elim (FQ.f5 frk5000 2 high.eq d1x0 d8x0 d0x0 d6x0 d7x0)
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (15) with d8x0|d8x0
          ·exact False.elim (FQ.f2 frk2000 4 d7x0 d8x0 ay)
          ·rcases step53 r (103) with d9x0|d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d2x1 d3x0 d10x0)
            ·rcases step53 b (0) with d11x0|d11x0
             ·rcases step53 i (0) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 16 high.eq d1x0 d10x0 d7x0 d0x0 high.w5 d12x0 d6x0)
              ·exact False.elim (FQ.f3 frk3000 1 d12x0 d2x1 d3x0 h.q.he.2)
             ·exact False.elim (FQ.f4 frk4000 1 d11x0 d2x1 h.bi d3x0 h.q.he.2)
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (16) with d10x0|d10x0
            ·exact False.elim (FQ.f6 frk6000 1 high.eq d1x0 d9x0 d0x0 d10x0 d6x0 ay)
            ·rcases step53 r (104) with d11x0|d11x0
             ·rcases splitGap53 h.q.hp (by decide) (51) with d12x0|d12x0
              ·exact False.elim (FQ.f2 frk2000 5 d9x0 d12x0 h.q.he.2)
              ·exact False.elim (FQ.f4 frk4000 4 h.q.hi d2x1 d12x0 d3x0 d11x0)
             ·exact False.elim (FQ.f6 frk6000 2 high.eq d1x0 d11x0 d0x0 d5x0 d6x0 ay)
        ·rcases step53 e (0) with d7x0|d7x0
         ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d2x1 d3x0 d7x0)
         ·rcases step53 p (152) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 15 d1x0 high.eq d6x0 h.pay.pole.1 h.q.hc un high.w5 d4x3 d5x0 h.bi d8x0 d3x0 h.q.he.2 ay ζ
          ·rcases step53 r (104) with d9x0|d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 16 d1x0 high.eq d7x0 d6x0 h.q.hi h.pay.pole.1 h.q.hc un high.w5 d4x3 h.bi d3x0 d9x0 ay ζ
           ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 17 d1x0 high.eq d7x0 d9x0 d6x0 h.q.hi h.pay.pole.1 h.q.hc un d4x3 d5x0 h.bi d3x0 ay ζ
       ·rcases step53 k (110) with d6x0|d6x0
        ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 17 high.eq d1x0 d2x1 d0x0 d5x0 high.w5 ya d3x0 d6x0 h.q.he.2)
        ·rcases splitGap53 h.q.hp (by decide) (52) with d7x0|d7x0
         ·exact False.elim (FQ.f11 (x8:=0) (x9:=0) (x10:=0) frk11000 18 high.eq hg d2x1 d5x0 high.w5 d7x0 ya d3x0 h.q.he.2)
         ·rcases step53 a (38) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 18 d1x0 high.eq h.pay.floor h.q.hi h.pay.pole.1 h.q.hc un d2x1 d0x0 d7x0 h.bi d3x0 ay d8x0 ζ
          ·rcases step53 p (141) with d9x0|d9x0
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d2x1 d3x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 19 d1x0 high.eq h.pay.floor d10x0 d6x0 h.pay.pole.1 h.q.hc un d7x0 high.w5 h.bi d9x0 d3x0 ay ζ
           ·rcases step53 e (0) with d10x0|d10x0
            ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d2x1 d3x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 20 d1x0 d10x0 d6x0 d9x0 d8x0 h.q.hi h.pay.pole.1 h.q.hc un d7x0 high.w5 h.bi d3x0 ay ζ
     ·exact False.elim (FQ.f6 frk6000 3 d3x0 d3x1 h.q.hi d2x2 h.q.he.2 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 21 d1x0 high.eq lm ie h.q.hi h.pay.pole.1 h.q.hc un h.q.he.1 d0x0 high.w5 d2x3 h.bi ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 21 d1x0 high.eq lm ie h.q.hi h.pay.pole.1 h.q.hc un h.q.he.1 d0x0 high.w5 d2x3 h.bi ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 22 d1x1 d1x0 high.eq lm h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14001 23 d1x0 high.eq lm h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 d1x1 high.w2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 0 high.eq lm h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.hv.1 un h.q.he.1 d1x1 cm high.w2 ζ
theorem cashP16x68pd6d64bc8dd:Rules53 .p 16 ⟨20000009500,20000003000,-6727095494,4423509955,9241774152,-5279556026,-3138024102,1319889007,977784751,5000,401241595,6000,-5258374730,2362799398,595444844,0,479433559⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 0 z0x0 ezr h.so yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.cz z0x1 z0x3 h.q.hr ut h.q.hs re ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 1 z0x0 ezr h.so yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos z0x1 h.q.hr z0x3 z0x4 ut h.q.hs re ζ
  ·rcases h.zero67 with d0x0|d0x0|d0x0|⟨d0x0,d0x1⟩|d0x0|d0x0|d0x0
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·exact False.elim (FQ.f1 frk1000 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 2 z0x0 ezr d1x2 av erz h.q.hL yn h.q.hi h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.ha z0x1 h.bi hz.hw ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 3 z0x0 h.pay.floor ezr h.q.hL h.pay.pole.1 h.q.hc h.pay.pos h.cz h.q.hr z0x1 ut h.bi d0x0 re h.limit ay ζ
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 4 z0x0 h.q.hv.2 erz h.q.hL d0x0 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 d2x0 z0x1 h.bi d1x0 h.limit ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 5 z0x0 ezr h.q.hv.2 uv h.q.hL d0x0 h.pay.pole.1 h.q.hc h.cz un h.q.he.1 z0x1 h.bi d2x0 h.limit ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 6 z0x0 h.q.hv.2 erz h.q.hL d0x0 yn h.pay.pole.1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 h.bi d1x0 d2x0 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 7 z0x0 ez erz h.q.hL d2x0 h.pay.pole.1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 h.bi d1x0 h.limit ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 8 z0x0 h.q.hv.2 erz h.q.hL d2x1 h.pay.pole.1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 h.bi d1x0 h.limit ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 9 z0x0 ez erz h.q.hL d2x0 d0x0 yn h.pay.pole.1 h.q.hc h.cz h.q.hv.1 h.q.he.1 z0x1 h.bi d1x0 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 10 z0x0 ez erz h.q.hL d2x0 h.pay.pole.1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 h.bi d1x0 h.limit ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 11 z0x0 h.q.hv.2 erz h.q.hL d2x0 yn h.pay.pole.1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 h.bi d1x0 ay ζ
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·exact False.elim (FQ.f1 frk1000 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 12 z0x0 ezr d2x2 erz h.q.hL d0x0 h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.he.1 d1x0 z0x1 az h.bi ay ζ
   ·rcases h.zero67plus with d1x0|d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 13 z0x0 ezr h.q.hv.2 erz h.q.hL d0x1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 d1x0 z0x1 h.bi h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 14 z0x0 ezr ez h.q.hL d0x1 h.q.hc h.cz h.q.hr un h.q.he.1 z0x1 ut h.bi d1x0 h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 15 z0x0 ezr h.q.hL d0x1 d0x0 yn h.pay.pole.1 h.q.hc h.cz h.q.hr h.q.he.1 z0x1 ut h.bi hz.hw d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 16 z0x0 ezr h.q.hv.2 erz h.q.hL d1x0 d0x0 h.q.hc h.cz h.q.he.1 z0x1 ut h.bi hz.hw h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 17 z0x0 ezr ez erz h.q.hL d1x1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut h.bi h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 18 z0x0 ezr erz h.q.hL d1x0 d0x0 yn h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut h.bi ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 19 z0x0 ezr ez erz h.q.hL d1x0 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut h.bi h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 20 z0x0 ezr ez erz h.q.hL d0x0 d1x0 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut h.bi ay ζ
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 21 z0x0 ezr d1x1 h.q.hL d0x0 yn h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.he.1 h.q.ha z0x1 az h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 22 z0x0 ezr h.q.hv.2 h.q.hL d0x0 h.pay.pole.1 h.q.hc h.cz h.q.hr h.q.he.1 z0x1 ut h.bi d1x1 h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16000 23 z0x0 ez erz h.q.hL d0x0 yn h.q.hc h.cz h.q.hv.1 h.q.he.1 z0x1 ut d1x3 h.bi d1x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 0 z0x0 erz h.q.hL d0x0 yn h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut d1x3 h.bi d1x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 1 z0x0 ez d1x2 erz h.q.hL yn h.q.hc h.cz h.q.hv.1 h.q.he.1 z0x1 ut d1x3 h.bi d1x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 2 z0x0 ez erz h.q.hL d0x0 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut d1x3 h.bi d1x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 3 z0x0 h.q.hv.2 erz h.q.hL d0x0 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut d1x3 h.bi d1x0 ay ζ
   ·rcases h.zero67plus with d1x0|d1x0|d1x0|d1x0|⟨d1x0,d1x1⟩|d1x0|d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 4 z0x0 ezr h.q.hv.2 h.q.hL d0x0 h.q.hc h.cz h.q.hv.1 h.q.he.1 d1x0 z0x1 h.bi re hz.hw h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 5 z0x0 ezr h.q.hv.2 h.q.hL d0x0 h.pay.pole.1 h.q.hc h.cz h.q.hr h.q.he.1 z0x1 ut h.bi d1x0 h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 6 z0x0 ezr h.q.hv.2 h.q.hL d0x0 yn h.pay.pole.1 h.q.hc h.cz h.q.he.1 z0x1 ut h.bi re hz.hw d1x0 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 7 z0x0 ezr erz h.q.hL d1x0 d0x0 h.q.hc h.pay.pos h.cz h.q.he.1 z0x1 ut h.bi hz.hw h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 8 z0x0 ezr h.q.hv.2 erz h.q.hL d1x1 h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 ut h.bi h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 9 z0x0 ezr ez erz h.q.hL d1x0 d0x0 yn h.pay.pole.1 h.q.hc h.cz h.q.he.1 z0x1 ut h.bi hz.hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 10 z0x0 ezr h.q.hv.2 h.q.hL d1x0 h.pay.pole.1 h.q.hc h.cz h.q.hr h.q.he.1 z0x1 ut h.bi hz.hw h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 11 z0x0 ezr h.q.hv.2 h.q.hL d1x0 yn h.pay.pole.1 h.q.hc h.cz h.q.hr h.q.he.1 z0x1 ut h.bi hz.hw ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 12 z0x0 ezr ez h.q.hL d0x0 yn h.pay.pole.1 h.q.hc h.cz h.q.hr h.q.he.1 z0x1 ut h.bi hz.hw ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 13 z0x0 ezr h.q.hL yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.hr z0x1 z0x2 ut h.bi re hz.hw ζ
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 14 d0x0 ezr d1x1 erz h.q.hL yn h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.he.1 h.q.ha z0x1 z0x0 az h.bi ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 15 d0x0 ez h.so h.q.hv.2 h.q.hL h.q.hc h.pay.pos h.cz h.q.hv.1 z0x1 z0x0 ut d1x0 d1x1 h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 16 h.q.hv.2 erz h.q.hL h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 z0x0 ut d1x3 h.bi d1x0 h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 17 d0x0 erz h.q.hL h.q.hc h.cz h.q.hv.1 h.q.hr h.q.he.1 z0x1 z0x0 ut d1x3 h.bi d1x0 h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 18 ez d1x2 erz h.q.hL yn h.q.hc h.cz h.q.hv.1 h.q.he.1 z0x1 z0x0 ut d1x3 h.bi d1x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 19 d0x0 h.q.hv.2 h.q.hL h.q.hc h.cz h.q.hv.1 h.q.hr z0x1 z0x0 ut d1x3 h.bi d1x0 re h.limit ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 20 d0x0 ezr h.q.hv.2 h.q.hL h.pay.pole.1 h.q.hc h.cz h.q.hr z0x1 z0x0 ut d1x3 h.bi re h.limit ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 21 h.pay.floor ezr d0x1 erz h.q.hL yn h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.he.1 h.q.ha z0x1 z0x0 az h.bi ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 22 ezr ez av erz h.q.hL yn h.q.hc h.cz h.q.hv.1 h.q.he.1 z0x1 z0x0 ut d0x0 az h.bi ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16001 23 z0x0 h.so h.q.hL kwz yn h.q.hi h.q.hc h.pay.pos h.cz un z0x2 kz ut uk h.q.he.2 ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 0 z0x0 h.so h.q.hL kwz yn h.q.hi h.q.hc h.pay.pos un z0x1 z0x2 kz ut uk h.q.he.2 ζ
  ·rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (FQ.f6 frk6000 4 ez kwz h.q.hv.1 z0x0 d0x0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk16002 1 z0x1 h.so h.q.hL yn h.q.hi h.q.hc h.pay.pos h.cz un h.q.he.1 d0x0 kz ut z0x0 uk ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 0 z0x1 h.so uv h.q.hL yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.cz hg ut d0x0 cm uk h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 1 z0x1 d0x0 h.so av h.q.hL yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.cz h.q.hv.1 un hg z0x0 cm h.q.he.2 ζ
  ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 2 h.so h.q.hL yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.cz h.q.hv.1 hg z0x2 z0x1 d1x0 cm d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 3 d1x0 h.so av h.q.hL yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.cz h.q.hv.1 un hg z0x2 z0x1 cm h.q.he.2 ζ
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 4 h.so h.q.hL h.q.hi h.b0 h.pay.pos h.cz h.q.hv.1 hg d0x1 d0x2 z0x2 z0x1 d1x0 cm um h.q.he.2 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 5 d1x0 h.so h.q.hL h.q.hi h.b0 h.pay.pos h.cz h.q.hv.1 hg d0x1 d0x2 z0x2 z0x1 cm um h.q.he.2 ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 6 z0x0 her h.so av yn h.q.hi h.b0 h.pay.pos h.cz z0x1 h.q.hv.1 z0x2 ut cm gr ef ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 7 her h.q.hv.2 av h.q.hL yn h.q.hi h.pay.pos h.cz z0x1 ut z0x0 cm h.bi gr h.q.he.2 hw ay ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 0 hk h.so av yn h.q.hi h.q.hc h.pay.pos h.cz hL h.q.hv.1 h.q.ha hg wax1 ut hs d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 1 hk h.so av yn h.q.hi h.q.hc h.pay.pos h.cz hL h.q.hv.1 hg wax1 ut hs d0x0 wax0 h.q.he.2 ay ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 2 hk h.so av yn h.q.hi h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.ha hg wax3 wax1 ut hs d0x0 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 3 hk h.so av yn h.q.hi h.q.hc h.pay.pos h.cz h.q.hv.1 hg wax3 wax1 ut hs d0x0 wax0 h.q.he.2 ay ζ
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 4 hk h.so av yn h.q.hi h.q.hc h.pay.pos h.cz h.q.hv.1 h.q.ha hg wax1 ut hs d0x0 wax3 wax0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 5 hk h.so av yn h.q.hi h.q.hc h.pay.pos h.cz h.q.hv.1 hg wax1 ut hs wax3 d0x0 wax0 h.q.he.2 ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 8 g0x0 hk h.so ue yn h.q.hi h.q.hc h.pay.pos h.cz rv ut hs wax0 wax2 h.q.hs re ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 6 hk y h.so av yn h.q.hi h.pay.pos h.cz hL h.q.hv.1 h.q.ha g0x0 ut hs d0x0 cm lmu h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk18000 7 hk y ue yn h.q.hi h.pay.pos h.cz h.q.hv.1 un g0x0 ut hs d0x0 h.q.hs cm lmu h.bi ζ
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact False.elim (FQ.f8 frk8000 0 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact False.elim (FQ.f8 frk8000 1 wax0 high.eq h.so h.q.hv.2 hw h.b0 h.q.hv.1 h.q.ha hg)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 9 wax0 high.eq h.so av hw la yn h.b0 h.q.hc h.pay.pos h.cz wax1 h.q.hv.1 hg wax2 ut h.q.he.2 ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (14) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 10 wax0 high.eq av la h.q.hL yn h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz h.q.hv.1 hg wax1 d1x0 d0x0 h.q.he.2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 11 wax0 g0x0 high.eq d1x0 h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz h.q.hv.1 wax1 d0x0 h.q.he.2 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 12 wax0 high.eq h.so h.q.hL h.q.hi h.b0 h.q.hc h.pay.pos h.cz h.q.hv.1 hg d0x1 d0x2 wax1 um h.q.he.2 ay ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 13 wax0 high.eq av la yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz wax1 h.q.hv.1 hg wax3 d0x0 h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 14 wax0 high.eq h.so h.q.hi h.b0 h.q.hc h.pay.pos h.cz wax1 h.q.hv.1 hg d0x1 d0x2 wax3 um h.q.he.2 ay ζ
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (11) with d1x0|d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact False.elim (FQ.f8 frk8000 2 wax0 high.eq h.so h.b0 h.q.hv.1 h.q.ha hg d2x0 d1x0)
      ·rcases step53 r (10) with d3x0|d3x0
       ·exact False.elim (FQ.f8 frk8000 3 wax0 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d3x0)
       ·rcases step53 w (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 15 wax0 g0x0 d2x0 d3x0 h.q.hv.2 h.q.hL yn h.pay.pole.1 h.q.hc h.pay.pos h.cz wax2 h.bi d0x0 h.q.he.2 d4x0 ζ
        ·exact False.elim (FQ.f6 frk6000 5 wax0 d4x0 h.so h.q.hv.2 h.b0 h.q.hv.1 d1x0)
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact False.elim (FQ.f2 frk2000 6 d1x0 d3x0 h.q.he.2)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 16 wax0 g0x0 high.eq d1x0 h.so h.q.hL h.q.hi h.b0 h.q.hc h.pay.pos h.cz h.q.hv.1 d2x0 wax2 d3x0 d0x0 ay ζ
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·exact False.elim (FQ.f2 frk2000 6 d1x0 d4x0 h.q.he.2)
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 17 wax0 g0x0 high.eq d1x0 h.q.hL yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.cz wax2 d4x0 h.bi d3x0 d0x0 d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 18 wax0 d3x0 high.eq d3x1 h.so h.q.hL yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz hg wax2 d0x0 h.q.he.2 ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact False.elim (FQ.f2 frk2000 7 d2x1 d3x0 ay)
       ·rcases step53 r (12) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 19 wax0 high.eq h.so h.q.hL h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz h.q.hv.1 hg d2x1 wax2 d3x0 d4x0 d0x0 h.q.he.2 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 20 wax0 g0x0 high.eq d4x0 h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz wax2 d3x0 d2x2 d0x0 h.q.he.2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 21 wax0 high.eq h.so h.q.hL h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.cz h.q.hv.1 hg wax2 d2x2 d0x0 h.q.he.2 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 22 wax0 high.eq h.so h.q.hL h.q.hi h.b0 h.q.hc h.pay.pos h.cz h.q.hv.1 hg d0x1 d0x2 wax2 um h.q.he.2 ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17000 23 wax0 g0x0 high.eq lm av yn h.q.hi h.q.hc h.pay.pos h.cz wax1 un wax2 ut h.bi h.q.he.2 high.w2 ζ
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 0 g0x0 high.eq lm h.pay.floor d1x1 ie av h.q.hL yn h.q.hc h.pay.pos h.cz wax1 wax0 h.bi d0x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 1 g0x0 high.eq h.q.hv.2 h.q.hL d1x1 yn h.q.hc h.cz h.q.hv.1 wax1 ut wax0 d1x2 d1x3 h.bi d1x0 high.w2 ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 2 g0x0 high.eq lm h.q.hL yn h.q.hc h.cz d1x1 wax1 ut wax0 d1x3 h.bi d1x0 d0x0 h.q.he.2 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 g0x0 high.eq lm ie h.q.hL h.q.hc h.cz h.q.hv.1 h.q.he.1 wax1 ut wax0 d1x1 d1x3 h.bi d1x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 3 g0x0 high.eq lm ie h.q.hL h.q.hc h.cz h.q.hv.1 h.q.he.1 wax1 ut wax0 d1x1 d1x3 h.bi d1x0 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 4 g0x0 d0x0 high.eq d0x1 h.pay.floor h.q.hv.2 h.q.hL yn h.pay.pole.1 h.q.hc h.cz wax1 wax0 h.bi d0x5 h.q.he.2 high.w2 ζ
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 5 g0x0 high.eq lm h.pay.floor d0x1 h.q.hv.2 ie av h.q.hL yn h.q.hc h.cz h.q.hv.1 wax1 ge8 h.bi ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 6 g0x0 high.eq h.q.hv.2 h.q.hL d0x1 yn h.q.hc h.cz h.q.hv.1 wax1 ut ge8 d0x2 d0x3 h.bi d0x0 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 7 g0x0 high.eq lm h.q.hv.2 h.q.hL h.q.hc h.cz wax1 ut high.w5 ge8 d0x3 h.bi d0x0 h.q.he.2 high.w2 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 g0x0 high.eq lm ie h.q.hL h.q.hc h.cz h.q.hv.1 h.q.he.1 wax1 ut ge8 d0x1 d0x3 h.bi d0x0 ay ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 8 g0x0 high.eq lm ie h.q.hL h.q.hc h.cz h.q.hv.1 h.q.he.1 wax1 ut ge8 d0x1 d0x3 h.bi d0x0 ay ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 9 g0x1 g0x0 high.eq h.so av la h.q.hL yn h.q.hi h.b0 h.pay.pos h.cz h.q.hv.1 y ut d0x0 h.q.he.2 ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 10 d0x0 g0x1 g0x0 high.eq h.so av la yn h.q.hi h.b0 h.pay.pos h.cz d0x1 h.q.hv.1 y ut h.q.he.2 ζ
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases step53 r (21) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 11 g0x1 g0x0 high.eq av h.q.hL yn h.pay.pos h.cz h.q.hv.1 h.q.ha y d0x0 ut h.bi d2x0 h.q.he.2 high.w2 ζ
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 12 g0x1 g0x0 high.eq lm d2x0 av h.q.hL h.q.hi h.pay.pos h.cz y d0x0 ut h.bi d1x0 h.q.he.2 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 13 g0x1 g0x0 d1x0 high.eq d1x1 h.q.hL yn h.q.hi h.pay.pole.1 h.pay.pos h.cz y d0x0 h.bi d1x5 h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 14 g0x0 high.eq h.so av la h.q.hL yn h.q.hi h.b0 h.pay.pos h.cz h.q.hv.1 y g0x1 ut d0x0 h.q.he.2 ζ
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (15) with d2x0|d2x0
     ·exact False.elim (FQ.f6 frk6000 6 g0x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d2x0 h.q.he.2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 15 d0x0 g0x0 high.eq lm yn h.q.hi h.pay.pole.1 h.pay.pos h.cz d0x1 h.q.hv.1 y d2x0 g0x1 h.bi d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 16 d0x0 g0x0 high.eq h.so h.q.hi h.b0 h.pay.pos h.cz d0x1 h.q.hv.1 d1x1 d1x2 y g0x1 um h.q.he.2 ay ζ
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 17 g0x0 high.eq lm h.pay.floor av h.q.hL yn h.pay.pos h.cz un y d0x0 g0x1 ut h.bi h.q.he.2 high.w2 ζ
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk17001 18 high.eq lm av la h.q.hL yn h.q.hi h.b0 h.pay.pos h.cz h.q.hv.1 h.q.ha y ut g0x1 cm h.q.he.2 ζ
theorem cashE1024x68p5721477724:EvenRules53 1024 ⟨1714412510,1583548609,-3339644586,720463233,949376561,-1669823793,-993948078,33550609,318072363,2531130729,27592211,6000,6000,0,0,0,0⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  rcases cost with d0x0|d0x0|d0x0
  ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 13 d0x0 ezr ez h.so erz yn h.q.hc h.pay.pos h.q.hv.1 d1x0 az h.bi ay ζ
   ·rcases step53 k (-1) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 14 ez h.so erz yn h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 h.q.hr kz ut d2x0 ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases step53 r (0) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 15 d0x0 d2x0 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos ut h.bi d3x0 d4x0 re ζ
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 16 d0x0 ez d4x0 erz h.pay.pole.1 h.q.hc h.pay.pos ut d5x0 h.bi d3x0 d1x1 ay ζ
       ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 17 d0x0 ez d4x0 erz h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 d5x0 ut d6x0 h.bi ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 18 d0x0 ez h.so erz h.pay.pole.1 h.q.hc h.pay.pos d6x0 ut h.bi d3x0 d1x1 ay ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 19 d0x0 d3x0 ve d3x1 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos vr h.bi d1x1 d3x5 ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 20 d0x0 ez h.so d1x1 d1x2 h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 ut d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 frk5000 3 d0x0 d1x1 d1x2 d4x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 21 d0x0 d2x0 h.so h.q.hi h.pay.pole.1 h.q.hc h.pay.pos d4x0 ut az d3x0 h.q.he.2 ay ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 22 d3x0 ve yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos vr kz h.bi d3x5 vw ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 20 d0x0 ez h.so d1x1 d1x2 h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 ut d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 frk5000 3 d0x0 d1x1 d1x2 d4x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 23 d0x0 h.so h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos d4x0 ut az d3x0 h.q.he.2 ay ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 22 d3x0 ve yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos vr kz h.bi d3x5 vw ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 20 d0x0 ez h.so d1x1 d1x2 h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 ut d2x0 ay ζ
    ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
      ·exact False.elim (FQ.f5 frk5000 3 d0x0 d1x1 d1x2 d4x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13001 0 d0x0 d2x0 h.q.hi h.pay.pole.1 h.q.hc h.pay.pos d4x0 ut az h.bi d3x0 h.q.he.2 ay ζ
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
      exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 22 d3x0 ve yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos vr kz h.bi d3x5 vw ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 20 d0x0 ez h.so d1x1 d1x2 h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 ut d2x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13001 1 d0x0 ez d2x0 h.so d1x1 erz h.pay.pole.1 h.q.hc h.pay.pos ut d1x3 h.bi ay ζ
   ·rcases step53 k (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13000 20 d0x0 ez h.so d1x1 d1x2 h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hv.1 ut d2x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13001 2 d0x0 ez d2x0 h.so d1x1 erz h.b0 h.pay.pole.1 h.q.hc ut d1x3 h.q.he.2 ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13001 3 h.pay.floor ez h.so erz h.pay.pole.1 h.q.hc h.q.he.1 d0x0 ut az h.bi hz.hw ay ζ
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk13001 4 ez h.so kwz yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos d0x0 uk h.q.he.2 ζ
 ·intro k r e w a H G c b v i p T u h lev hb0 hg ie hw
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  rcases step53 k (2) with d0x0|d0x0
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 1 h.so ie yn h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.hr h.q.he.1 hg ur d1x0 hw ζ
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 2 d1x0 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos d1x2 hg d2x0 d1x5 ζ
    ·exact False.elim (FQ.f5 frk5000 4 d1x0 h.q.hv.2 d2x0 d0x0 hw)
  ·rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
   ·rcases splitMultiple53 hb0 (by decide) (0) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 3 h.pay.floor d0x0 ie av yn h.q.hi h.pay.pole.1 h.q.hc un hg d2x0 d1x0 h.bi h.q.he.2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 4 h.pay.floor ie av yn h.q.hi h.q.hc un hg d2x0 rb d1x0 h.bi h.q.he.2 hw ζ
   ·rcases step53 k (3) with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 5 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos hg d1x0 ut d2x0 hw ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 6 d2x0 h.so ie av yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos hg h.bi h.q.he.2 hw ay ζ
 ·intro k r e w a H G c b v i p T u h lev hb0 high
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high.toHigh53
  rcases splitGap53 h.q.hp (by decide) (341) with d0x0|d0x0
  ·rcases step53 r (682) with d1x0|d1x0
   ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 19 lm h.q.hv.2 ie h.q.hv.1 h.q.ha hg d1x0)
   ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
    ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (2) with d4x0|d4x0
      ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11000 20 high.eq h.so h.q.hv.2 h.b0 h.q.hv.1 h.q.ha hg d4x0 d0x0 h.q.he.2)
      ·rcases h.mains60 high.toHigh53 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases h.cash67 with d6x0|⟨d6x0,d6x1⟩
        ·exact False.elim (FQ.f1 frk1000 0 d5x0 d6x0)
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 7 d3x0 high.eq lm h.pay.floor d1x0 h.q.hv.2 h.q.hc un d4x0 d6x1 d0x0 h.bi d2x0 ay ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 8 d3x0 high.eq d1x0 d5x1 yn h.pay.pole.1 h.q.hc d4x0 ut d5x2 d5x3 d0x0 h.bi d2x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 9 d3x0 high.eq lm yn h.pay.pole.1 h.q.hc d5x1 d4x0 ut d5x3 d0x0 h.bi d2x0 h.q.he.2 ζ
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 high.eq lm h.q.hv.2 ie h.q.hv.1 hg d5x1 d0x0)
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 21 high.eq lm h.q.hv.2 ie h.q.hv.1 hg d5x1 d0x0)
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 22 d3x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d0x0 h.q.he.2)
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11000 23 d3x0 lm h.q.hv.2 h.q.hv.1 h.q.ha d0x0 h.q.he.2)
     ·exact False.elim (FQ.f11 (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 0 lm h.q.hv.2 h.q.hv.1 h.q.ha d3x0 d0x0 h.q.he.2)
    ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 1 d2x0 high.eq d2x1 h.q.hv.2 hg d0x0 h.q.he.2 high.w2)
  ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases splitGap53 h.q.hp (by decide) (409) with d4x0|d4x0
      ·rcases step53 k (613) with d5x0|d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 10 high.eq h.so h.q.hv.2 ie yn h.b0 h.q.hc h.pay.pos h.q.hv.1 un h.q.ha hg ut d5x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 11 high.eq d5x0 la yn h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.ha hg d3x0 ut d4x0 d1x0 ζ
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·rcases h.uCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4⟩
        ·rcases splitGap53 h.modT (by decide) (0) with d7x0|d7x0
         ·exact False.elim (FQ.f2 frk2000 8 d5x0 d7x0 d6x0)
         ·rcases step53 k (614) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 12 h.so ie yn h.b0 h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg d4x0 d7x0 d8x0 ζ
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 13 d2x0 high.eq d8x0 yn h.q.hi h.q.hc h.pay.pos un h.q.he.1 d3x0 d7x0 h.bi d1x0 ay ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 14 high.eq h.so ie h.b0 h.q.hc h.pay.pos h.q.he.1 hg d5x0 d6x2 d3x0 d1x0 um ay ζ
       ·rcases step53 k (614) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 15 h.so ie yn h.b0 h.q.hc h.pay.pos h.q.hv.1 un h.q.he.1 hg d4x0 ut d6x0 ζ
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 16 d2x0 high.eq d6x0 yn h.q.hi h.pay.pole.1 h.q.hc h.pay.pos h.q.he.1 d3x0 ut h.bi d1x0 d5x0 ζ
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
        ·exact False.elim (FQ.f2 frk2000 7 d5x1 d6x0 ay)
        ·rcases step53 r (820) with d7x0|d7x0
         ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 2 high.eq h.so ie h.b0 h.q.hv.1 hg d5x1 d4x0 d3x0 d7x0)
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 17 d7x0 h.so h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos h.q.he.1 hg d6x0 d3x0 ut d1x0 ζ
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 18 high.eq h.pay.floor h.so h.q.hv.2 h.b0 h.pay.pole.1 h.q.hc h.q.hv.1 hg d3x0 ut d5x2 h.q.he.2 ay ζ
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
       ·exact False.elim (FQ.f1 frk1000 0 d4x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 19 d2x0 high.eq lm h.pay.floor ie h.q.hc un h.q.he.1 d3x0 high.w5 d5x1 h.bi d1x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 20 d2x0 high.eq d4x1 h.q.hi h.pay.pole.1 h.q.hc h.q.he.1 d3x0 d0x0 ut d4x3 h.bi d1x0 ay ζ
      ·rcases h.highCash64 high.toHigh53 with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
       ·exact False.elim (FQ.f1 frk1000 0 d5x0 d4x0)
       ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 3 high.eq d2x0 h.q.hi d4x1 d0x0 d4x2 d1x0 d5x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 21 d2x0 high.eq h.q.hi h.pay.pole.1 h.q.hc d4x1 d3x0 d0x0 ut d5x2 d5x3 h.bi d1x0 ay ζ
       ·rcases step53 b (0) with d6x0|d6x0
        ·rcases step53 i (0) with d7x0|d7x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d8x0|d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 22 d2x0 high.eq h.q.hi h.pay.pole.1 h.q.hc d4x1 d3x0 d0x0 ut d5x3 d8x0 d6x0 d1x0 ay ζ
          ·rcases splitGap53 h.q.hp (by decide) (342) with d9x0|d9x0
           ·rcases step53 k (853) with d10x0|d10x0
            ·exact False.elim (FQ.f11 (x9:=0) (x10:=0) frk11001 4 d2x0 lm d4x1 d3x0 d8x0 high.w5 ya d7x0 d1x0 d10x0)
            ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14002 23 d2x0 high.eq d10x0 h.pay.pole.1 h.q.hc d8x0 ut high.w5 d5x3 d9x0 ya d7x0 d6x0 d1x0 ζ
           ·rcases step53 r (686) with d10x0|d10x0
            ·exact False.elim (FQ.f4 frk4000 5 h.q.hi d4x1 d9x0 d1x0 d10x0)
            ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (3) with d11x0|d11x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 0 d2x0 high.eq d10x0 h.q.hi h.pay.pole.1 h.q.hc d4x1 d3x0 ut d5x3 d11x0 d6x0 d1x0 ay ζ
             ·rcases splitGap53 h.q.hp (by decide) (343) with d12x0|d12x0
              ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 5 high.eq hg d11x0 high.w5 d12x0 ya d7x0 h.q.he.2)
              ·rcases step53 k (854) with d13x0|d13x0
               ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 6 d2x0 d4x1 d3x0 d12x0 high.w5 d7x0 d1x0 d13x0)
               ·rcases splitGap53 h.q.hp (by decide) (345) with d14x0|d14x0
                ·rcases step53 a (14) with d15x0|d15x0
                 ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (6) with d16x0|d16x0
                  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 1 d2x0 high.eq d13x0 h.q.hi h.pay.pole.1 h.q.hc d4x1 ut high.w5 d5x3 d16x0 d6x0 d1x0 ay ζ
                  ·rcases step53 w (1371) with d17x0|d17x0
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 2 high.eq h.q.hi h.pay.pole.1 h.q.hc hg d3x0 d16x0 ut d5x3 d14x0 ya d6x0 d1x0 d17x0 ζ
                   ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 7 high.eq d2x0 d17x0 d4x1 high.w5 d7x0 d1x0 d15x0)
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 3 d2x0 high.eq d15x0 d13x0 h.pay.pole.1 h.q.hc ut high.w5 d5x3 d14x0 d7x0 d6x0 d1x0 ay ζ
                ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (8) with d15x0|d15x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 4 d2x0 high.eq h.q.hi h.pay.pole.1 h.q.hc d4x1 d3x0 d14x0 ut d5x3 d15x0 d6x0 d1x0 ay ζ
                 ·rcases step53 p (3248) with d16x0|d16x0
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d4x1 d1x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 5 d2x0 high.eq d17x0 h.pay.pole.1 h.q.hc d3x0 d15x0 ut high.w5 d5x3 d7x0 d6x0 d1x0 ay ζ
                  ·rcases step53 e (0) with d17x0|d17x0
                   ·exact False.elim (FQ.f3 frk3000 0 h.q.hi d4x1 d1x0 d17x0)
                   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 6 d2x0 d17x0 d16x0 h.q.hi h.pay.pole.1 h.q.hc d3x0 d14x0 d15x0 ut high.w5 d6x0 d1x0 ζ
         ·exact False.elim (FQ.f3 frk3000 1 d7x0 d4x1 d1x0 h.q.he.2)
        ·exact False.elim (FQ.f4 frk4000 1 d6x0 d4x1 h.bi d1x0 h.q.he.2)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 7 d2x0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.he.1 d3x0 ut high.w5 d4x3 h.bi d1x0 ay ζ
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 7 d2x0 high.eq lm ie h.pay.pole.1 h.q.hc h.q.he.1 d3x0 ut high.w5 d4x3 h.bi d1x0 ay ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 8 d2x1 d2x0 high.eq lm h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.he.1 ut d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 9 d2x0 high.eq lm h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.he.1 d2x1 ut d1x0 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 10 high.eq lm h.so yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos h.q.he.1 ut d2x1 cm d1x0 high.w2 ζ
   ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
    ·rcases splitMultiple53 hb0 (by decide) (2) with d3x0|d3x0
     ·rcases step53 w (1228) with d4x0|d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 11 d1x0 high.eq d1x1 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.q.hc h.pay.pos hg d1x5 d4x0 ζ
      ·exact False.elim (FQ.f11 (x5:=0) (x6:=0) (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 8 high.eq d1x1 d2x0 d4x0 d1x3 d3x0)
     ·rcases h.mains60 high.toHigh53 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
      ·exact False.elim (FQ.f1 frk1000 0 d4x0 d1x4)
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 12 d2x0 d1x0 high.eq d1x1 ie yn h.q.hi h.pay.pole.1 h.q.hc d3x0 d0x0 d4x3 h.bi d1x5 ζ
      ·exact False.elim (FQ.f11 (x7:=0) (x8:=0) (x9:=0) (x10:=0) frk11001 9 d1x0 high.eq d1x1 d2x0 h.q.hi d0x0 d4x2 high.w2)
      ·exact False.elim (FQ.f6 frk6000 7 d1x0 d1x1 ie d4x1 high.w2)
      ·exact False.elim (FQ.f6 frk6000 7 d1x0 d1x1 ie d4x1 high.w2)
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 13 d2x1 d2x0 d1x0 high.eq d1x1 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos d1x5 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 14 d2x0 d1x0 high.eq d1x1 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos d2x1 d1x5 high.w2 ζ
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk14003 15 d1x0 high.eq d1x1 h.so ie yn h.q.hi h.b0 h.pay.pole.1 h.pay.pos d2x1 cm d1x5 high.w2 ζ
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39

end UnitAffineLocal8x68

section UnitLocalP64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .p P ⟨1793853387,1771819788,-1759797004,422834632,952206974,-1375034586,-356308689,0,90682351,10,25016586,168849749,-459144313,3480327786,18571672,37128190,45580176⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kwz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,av,hmin,ezr,erz,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,hmin,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,hmin,erz,z0x0,z0x1,d1x0,d1x2,d1x3]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 p (10139) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,hmin,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,hmin,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,hmin,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
      ·rcases splitMultiple53 h.hd (by decide) (128) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d1x0,d1x3,d2x0,d4x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,d1x3,d2x0,d2x1,d2x5,ve,vr,vw]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,rb,hmin,ez,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,hmin,ez,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,hmin,hg,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hmin,gr,her,z0x1,z0x2]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,z0x0,z0x1,z0x2,d0x0]
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,ef,her,z0x0,z0x1,z0x2,d0x0,d1x0]
    ·rcases step53 r (2049) with d2x0|d2x0
     ·linarith only[hmin,hg,z0x0,d0x0,d1x1,d1x3,d2x0]
     ·rcases splitGap53 h.q.hp (by decide) (1024) with d3x0|d3x0
      ·linarith only[h.q.he.2,d2x0,d3x0]
      ·rcases splitMultiple53 hwke (by decide) (1537) with d4x0|d4x0
       ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (1025) with d5x0|d5x0
        ·linarith only[her,z0x0,d4x0,d5x0]
        ·rcases splitMultiple53 h4 (by decide) (256) with d6x0|d6x0
         ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d5x0,d6x0]
         ·rcases splitMultiple53 h.hd (by decide) (128) with d7x0|d7x0
          ·linarith only[z0x0,d6x0,d7x0]
          ·rcases step53 r (2065) with d8x0|d8x0
           ·linarith only[hg,z0x0,d0x0,d1x1,d1x3,d7x0,d8x0]
           ·rcases splitGap53 h.q.hp (by decide) (1032) with d9x0|d9x0
            ·linarith only[h.q.he.2,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (1549) with d10x0|d10x0
             ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d9x0,d10x0]
             ·rcases splitGap53 h.q.hp (by decide) (1033) with d11x0|d11x0
              ·linarith only[her,z0x0,d10x0,d11x0]
              ·rcases splitMultiple53 h4 (by decide) (258) with d12x0|d12x0
               ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d11x0,d12x0]
               ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d12x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,hmin,ie,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,hk,hs,hL,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,xmu,wax0,wax1,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hmin,hg,hk,hs,lmu,wax0,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uk,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hmin,hk,hX,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,ue,cm,hmin,hs,rv,lmu,xmu,g0x0,y,d0x0]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have hmin:2048≤H:=by unfold Level53 at lev;split at lev<;>omega
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have h4:4∣k-r+w:=by have :=dvd_trans h.hd hb0;omega
  have hwke:2∣k+w-e:=by have:=h.q.hp;omega
  have hg:=high.hi
  have ie:=high.src
  have hw:r+1≤w:=high.hw
  obtain ⟨lm,la,lb⟩:=h.peak high
  have g4:16∣G:=dvd_trans h.hd h.hg
  have hgap:4∣w-r-a+2*e:=by have:=h.q.hp;have:=high.eq;omega
  have htri:2∣3*r-2*G-e:=by have:=h.q.hp;omega
  have hkpe:4∣k+a+2*e:=by omega
  have hgre:2∣w-2*r-a+3*e:=by have:=h.q.hp;omega
  have hrp:2∣r-G-e:=by have:=h.q.hp;omega
  obtain ⟨rest,hb2,hb3,one,se⟩:=cost
  rcases h.bucket hg with g0x0|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩|⟨g0x0,g0x1⟩
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hmin,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 T (1519) with d2x0|d2x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d2x0]
       ·rcases splitMultiple53 h4 (by decide) (896) with d3x0|d3x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d1x0,d2x0,d3x0]
        ·rcases splitMultiple53 hkpe (by decide) (555) with d4x0|d4x0
         ·linarith only[h.q.he.1,h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d3x0,d4x0]
         ·rcases splitMultiple53 hgap (by decide) (342) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d5x0]
          ·rcases splitMultiple53 hkpe (by decide) (556) with d6x0|d6x0
           ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d5x0,d6x0]
           ·rcases splitGap53 h.q.hp (by decide) (684) with d7x0|d7x0
            ·linarith only[h.q.he.2,hg,high.eq,eq7,d5x0,d6x0,d7x0]
            ·rcases splitMultiple53 hgap (by decide) (343) with d8x0|d8x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d7x0,d8x0]
             ·rcases splitMultiple53 hwke (by decide) (2488) with d9x0|d9x0
              ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d8x0,d9x0]
              ·rcases splitMultiple53 hkpe (by decide) (558) with d10x0|d10x0
               ·linarith only[h.q.hv.1,h.q.ha,ie,lm,high.eq,g0x0,wax0,d8x0,d9x0,d10x0]
               ·rcases splitMultiple53 hrp (by decide) (-345) with d11x0|d11x0
                ·rcases step53 k (2237) with d12x0|d12x0
                 ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d11x0,d12x0]
                 ·rcases splitMultiple53 h.hd (by decide) (129) with d13x0|d13x0
                  ·linarith only[h.q.he.2,h.q.ha,high.eq,eq7,d11x0,d12x0,d13x0]
                  ·rcases splitMultiple53 hgap (by decide) (347) with d14x0|d14x0
                   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d13x0,d14x0]
                   ·rcases splitMultiple53 hwke (by decide) (2517) with d15x0|d15x0
                    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,high.eq,g0x0,wax0,d14x0,d15x0]
                    ·rcases splitGap53 h.modT (by decide) (386) with d16x0|d16x0
                     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d14x0,d15x0,d16x0]
                     ·rcases splitMultiple53 hkpe (by decide) (565) with d17x0|d17x0
                      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d16x0,d17x0]
                      ·rcases splitGap53 h.q.hp (by decide) (695) with d18x0|d18x0
                       ·linarith only[h.q.he.2,hg,high.eq,eq7,d14x0,d17x0,d18x0]
                       ·rcases splitMultiple53 hkpe (by decide) (566) with d19x0|d19x0
                        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d18x0,d19x0]
                        ·rcases splitMultiple53 hgap (by decide) (349) with d20x0|d20x0
                         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d19x0,d20x0]
                         ·rcases splitGap53 h.modT (by decide) (388) with d21x0|d21x0
                          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d20x0,d21x0]
                          ·rcases splitMultiple53 hkpe (by decide) (568) with d22x0|d22x0
                           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,high.eq,high.w2,g0x0,wax0,wax1,d20x0,d21x0,d22x0]
                           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,d1x0,d22x0]
                ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,av,lm,high.eq,g0x0,wax0,wax1,d0x1,d1x0,d10x0,d11x0]
      ·linarith only[d0x0,d1x4]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,d0x0,d0x2,d0x3]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (1365) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
       ·rcases splitMultiple53 hkpe (by decide) (555) with d3x0|d3x0
        ·linarith only[h.q.hi,h.q.ha,high.eq,high.w2,g0x0,wax0,d0x1,d1x0,d2x0,d3x0]
        ·rcases splitMultiple53 hwke (by decide) (2477) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d3x0,d4x0]
         ·rcases splitMultiple53 hgap (by decide) (342) with d5x0|d5x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d4x0,d5x0]
          ·rcases splitMultiple53 hkpe (by decide) (557) with d6x0|d6x0
           ·rcases step53 b (0) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d5x0,d6x0,d7x0]
            ·linarith only[h.q.he.2,h.bi,d0x1,d1x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (343) with d7x0|d7x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d6x0,d7x0]
            ·rcases splitMultiple53 hwke (by decide) (2490) with d8x0|d8x0
             ·rcases splitMultiple53 htri (by decide) (-1) with d9x0|d9x0
              ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d9x0]
              ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d7x0,d8x0,d9x0]
             ·rcases splitMultiple53 htri (by decide) (-1) with d9x0|d9x0
              ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d9x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d7x0,d9x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hmin,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,hmin,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hmin,la,high.eq,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,cm,hmin,lm,la,high.eq,g0x0,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,lm,high.eq,high.w2,g0x0,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalP64At2048x65

section UnitPointG128Skip63
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG128_skip_0_63:MixRules62 .skip 128 ⟨18490982,17534051,-16468080,3636100,9971401,-13606901,-4108910,0,1096271,50,247563,2127729,-3905088,20,34415,366767,296353⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.bi,h.cz,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,z0x0,z0x1,d1x2,d1x3]
    ·rcases step53 p (539) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,z0x0,z0x1,d1x3,d3x0,d4x0]
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d3x0,d3x1,d3x5,ve,vr]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,um,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,gr,her,hw,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hg ie hk hs hv hL hX cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·linarith only[h.q.hv.1,h.b0,h.so,d1x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d4x0]
       ·linarith only[h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,lmu,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   simp only[Main,TSpec62,skipSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (115) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0]
     ·rcases step53 r (114) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 a (0) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d5x0]
         ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d5x0]
        ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d0x0,d4x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
        ·linarith only[h.q.he.2,d0x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (57) with d4x0|d4x0
        ·linarith only[h.q.he.2,d0x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·linarith only[ay,d3x1,d4x0]
        ·rcases step53 r (116) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax1,d2x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d1x0,d2x0,d5x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d3x2]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d2x1,d2x2]
     ·rcases step53 r (116) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0]
   ·rcases step53 r (102) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0]
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,wax3,d1x0,d2x0,d2x1]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x1,d1x2]
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,d0x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x1]
     ·rcases step53 p (1013) with d1x0|d1x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.pole.1,un,av,lm,high.eq,high.w2,g0x0,wax0,y7,d0x2,d0x3,d1x0]
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (85) with d2x0|d2x0
       ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d2x0]
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·linarith only[h.q.he.2,d2x0,d3x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.w5,g0x0,wax0,y7,d0x0,d0x3,d1x0,d3x0]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d0x1,d0x2,d0x3]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x0,d0x1,d0x2,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·linarith only[d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x0]
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·rcases step53 r (256) with d6x0|d6x0
         ·linarith only[h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0,d6x0]
        ·rcases step53 k (256) with d6x0|d6x0
         ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d1x0,d4x0,d5x1,d6x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d6x0]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
        ·linarith only[h.q.hv.1,ie,lm,high.eq,d4x0,d5x1]
       ·linarith only[h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x1,d4x2]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·linarith only[ay,d4x1,d5x0]
        ·rcases step53 k (256) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·linarith only[h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d4x1,d6x0,d7x0]
          ·linarith only[h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d7x0]
         ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x1,d6x0]
      ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d3x1,d3x2]
     ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d2x0,d2x1,d3x0]
      ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d2x1,d2x5,d3x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitPointG128Skip63

section UnitLocalF128At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalF128At1024x65_0:Rules53 .f 1024 ⟨1854965632,1751438221,-1644932047,389078244,970096608,-1359167832,-120301282,0,263457629,10,24728100,165067781,-682479752,10000,47009072,14440552,15037660⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -1024 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,x0,y0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ur,ezr,erz,t0,y0,d0x1]
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,ue,erz,t0,y0,d1x0,d1x2,d1x3]
    ·rcases step53 k (289) with d2x0|d2x0
     ·rcases step53 p (4059) with d3x0|d3x0
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,h.pay.pole.1,re,un,ezr,t0,y0,d1x3,d2x0,d3x0,d4x0]
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0]
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         linarith only[h.q.he.1,h.q.hv.2,t0,d1x3,d2x0,d3x0,d5x0,d5x1,vr]
      ·rcases step53 k (288) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d1x3,d4x0]
       ·rcases step53 w (-32) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,y0,d1x3,d2x0,d3x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,y0,d1x3,d3x0,d4x0,d5x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,y0,d0x0,d1x3,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d1x3]
  ·have tf:4*(k-r+w)≤ -1024:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
     ·linarith only[h.q.hv.1,ez,kwz,tf,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,ut,kwz,y0,d0x0,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,av,uk,kwz,tf,y0,d0x0,d1x0,d1x2]
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,kwz,tf,y0,d0x0,d0x5,ve]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x1,d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,ut,av,cm,hg,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x1,d2x0]
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x1,d0x0,d0x1,d1x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,z0x0,z0x1,d0x0,d0x1,d2x0]
    ·rcases more (by omega) with d2x0|d2x0
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,av,cm,hg,z0x0,z0x1,d0x0,d2x0]
     ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,cm,hg,z0x0,z0x1,d0x0,d0x1,d2x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,gr,her,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g0x0|g0x0
  ·specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax0,wax1,wax2,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,g0x0,wax0,wax1,wax2,d0x0,d2x0,d2x1]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ue,cm,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,ur,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d5x0,d5x1]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,ue,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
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
  ·specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0]
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases splitGap53 h.q.hp (by decide) (460) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,d0x0]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.modT (by decide) (76) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (340) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d4x0]
        ·rcases step53 p (1319) with d5x0|d5x0
         ·rcases step53 a (1) with d6x0|d6x0
          ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0,d4x0,d5x0,d6x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0,d6x0]
         ·rcases step53 w (1366) with d6x0|d6x0
          ·rcases step53 a (0) with d7x0|d7x0
           ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0,d4x0,d7x0]
           ·rcases step53 b (0) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0,d6x0,d7x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ie,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0]
          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d3x0,d5x0,d6x0]
       ·rcases splitGap53 h.q.hp (by decide) (341) with d4x0|d4x0
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d3x2,d4x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,um,lm,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x1,d1x0,d4x0]
      ·rcases splitGap53 h.q.hp (by decide) (340) with d3x0|d3x0
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (853) with d5x0|d5x0
         ·rcases step53 p (1307) with d6x0|d6x0
          ·rcases step53 b (0) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·linarith only[h.q.he.1,h.q.ha,h.pay.floor,high.eq,high.w5,g0x0,wax0,d6x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,h.pay.floor,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,d7x0,d8x0]
           ·rcases step53 k (852) with d8x0|d8x0
            ·linarith only[h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,d7x0,d8x0]
          ·rcases step53 b (0) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·linarith only[h.q.he.1,lm,high.eq,g0x0,wax0,d5x0,d8x0]
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0,d8x0]
           ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.floor,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,um,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d4x2]
     ·linarith only[d0x0,d1x4]
    ·rcases splitGap53 h.q.hp (by decide) (340) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0]
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (853) with d3x0|d3x0
       ·linarith only[h.q.hc,h.q.hX,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d0x3,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (853) with d2x0|d2x0
      ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalF128At1024x65
