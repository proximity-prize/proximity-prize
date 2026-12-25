import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17990050 (.sub (.v 0) (.v 1))) (.mul 17701117 (.v 1))) (.mul (-16626131) (.v 2))) (.mul 4262410 (.v 3))) (.mul 9475149 (.sub (.v 4) (.v 5)))) (.mul (-13736960) (.v 6))) (.mul (-2879602) (.sub (.v 7) (.v 5)))) (.mul 385246 (.v 8))) (.mul 249928 (.v 9))) (.mul 2052059 (.v 10))) (.mul 486639 (.v 11))) (.mul 333924 (.v 12))) (.mul 239967 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr16:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr18:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr19:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr20:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr21:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr22:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr23:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def fr24:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr26:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr27:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr28:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr30:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr31:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def fr32:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr33:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr34:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr35:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr36:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr37:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr39:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr44:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr47:FQ.R:=.le (.v 9) (.k 479)
private noncomputable def fr48:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr49:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr51:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr52:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 128)
private noncomputable def fr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr54:FQ.R:=.le (.v 2) (.k 35)
private noncomputable def fr55:FQ.R:=.le (.v 6) (.k 479)
private noncomputable def fr56:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr57:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr59:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr60:FQ.R:=.le (.add (.k 479) (.k 1)) (.v 9)
private noncomputable def fr61:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr62:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr63:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr64:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr65:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr66:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr67:FQ.R:=.le (.mul (-8) (.k 128)) (.v 13)
private noncomputable def fr68:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr69:FQ.R:=.le (.mul (-12) (.k 128)) (.v 13)
private noncomputable def fr70:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr71:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr72:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr73:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr74:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17990050 (.sub (.v 0) (.v 1))) (.mul 17701117 (.v 1))) (.mul (-16626131) (.v 2))) (.mul 4262410 (.v 3))) (.mul 9475149 (.sub (.v 4) (.v 5)))) (.mul (-13736960) (.v 6))) (.mul (-2879602) (.sub (.v 7) (.v 5)))) (.mul 385246 (.v 8))) (.mul 50 (.v 6))) (.mul 249928 (.v 9))) (.mul 2052059 (.v 10))) (.mul (-5107979) (.v 15))) (.mul 486639 (.v 11))) (.mul 333924 (.v 12))) (.mul 239967 (.v 13))) (.k 0)
private noncomputable def fr75:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 8)
private noncomputable def fr76:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def fr77:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr81:FQ.R:=.le (.add (.mul 2 (.v 15)) (.v 14)) (.add (.v 7) (.v 4))
private noncomputable def fr82:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17990050 (.sub (.v 0) (.v 1))) (.mul 17701117 (.v 1))) (.mul (-16626131) (.v 2))) (.mul 4262410 (.v 3))) (.mul 9475149 (.sub (.v 4) (.v 5)))) (.mul (-13736960) (.v 6))) (.mul (-2879602) (.sub (.v 7) (.v 5)))) (.mul 385246 (.v 8))) (.mul 50 (.v 6))) (.mul 249928 (.v 9))) (.mul 2052059 (.v 10))) (.mul (-5107979) (.v 14))) (.mul 486639 (.v 11))) (.mul 333924 (.v 12))) (.mul 239967 (.v 13))) (.k 0)
private noncomputable def fr83:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr84:FQ.R:=.le (.sub (.v 14) (.k 128)) (.v 8)
private noncomputable def fr85:FQ.R:=.le (.k 128) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr87:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fr88:FQ.R:=.le (.v 14) (.v 4)
private noncomputable def fr89:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr91:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr93:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr94:FQ.R:=.le (.mul 5 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr95:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr96:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr97:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fr98:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr99:FQ.R:=.le (.mul (-5) (.k 128)) (.v 13)
private noncomputable def fr100:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 14) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr101:FQ.R:=.le (.v 15) (.k 128)
private noncomputable def fr102:FQ.R:=.le (.sub (.mul 4 (.v 14)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr103:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr104:FQ.R:=.le (.mul 2 (.k 128)) (.v 11)
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.k 128)) (.v 13)
private noncomputable def fr106:FQ.R:=.le (.v 15) (.mul 2 (.k 128))
private noncomputable def fr107:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def fr108:FQ.R:=.le (.k 128) (.v 12)
private noncomputable def fr109:FQ.R:=.le (.mul 9 (.k 128)) (.v 13)
private noncomputable def fr110:FQ.R:=.le (.v 15) (.mul 3 (.k 128))
private noncomputable def fr111:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr112:FQ.R:=.eq (.v 14) (.k 128)
private noncomputable def fr113:FQ.R:=.le (.mul 4 (.k 128)) (.v 11)
private noncomputable def fr114:FQ.R:=.le (.mul 3 (.k 128)) (.v 12)
private noncomputable def fr115:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr116:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr117:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr118:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr119:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr120:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr121:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr122:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr123:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr124:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr125:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr126:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr127:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr128:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr129:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr130:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr131:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 11)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 12)
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.k 128)) (.v 15)
private noncomputable def fr134:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 16))) (.v 13)
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr136:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 11)
private noncomputable def fr137:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 128))) (.v 12)
private noncomputable def fr138:FQ.R:=.le (.mul 2 (.k 128)) (.v 14)
private noncomputable def fr139:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 15))) (.v 13)
private noncomputable def fr140:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr141:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr142:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr143:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr145:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def fr146:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 14)) (.v 0))
private noncomputable def fr147:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr148:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 14)) (.v 4))
private noncomputable def fr149:FQ.R:=.le (.mul (-9) (.k 128)) (.v 13)
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 128))
private noncomputable def fr151:FQ.R:=.le (.v 4) (.k 115)
private noncomputable def fr152:FQ.R:=.le (.v 4) (.k 114)
private noncomputable def fr153:FQ.R:=.eq (.v 15) (.k 128)
private noncomputable def fr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr155:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def fr156:FQ.R:=.le (.add (.k 114) (.k 1)) (.v 4)
private noncomputable def fr157:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def fr158:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 6) (.v 7)) (.v 6)
private noncomputable def fr160:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr161:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 6)) (.v 4))
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 7))
private noncomputable def fr163:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr164:FQ.R:=.le (.add (.k 115) (.k 1)) (.v 0)
private noncomputable def fr165:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 57))
private noncomputable def fr166:FQ.R:=.le (.mul 2 (.add (.k 57) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr167:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def fr168:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr169:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr170:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 3 (.k 128))
private noncomputable def fr171:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr172:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr173:FQ.R:=.le (.v 1) (.k 116)
private noncomputable def fr174:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr175:FQ.R:=.le (.add (.k 116) (.k 1)) (.v 4)
private noncomputable def fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr177:FQ.R:=.le (.mul (-3) (.k 128)) (.v 13)
private noncomputable def fr178:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr179:FQ.R:=.le (.mul 0 (.k 128)) (.v 13)
private noncomputable def fr180:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr181:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr182:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 14) (.v 0))) (.v 6))
private noncomputable def fr183:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 14))
private noncomputable def fr186:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14))
private noncomputable def fr187:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)))) (.mul 2 (.v 9))
private noncomputable def fr188:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr189:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr190:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr192:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr193:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr194:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr195:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr196:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr197:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr198:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def fr199:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr200:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr201:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr202:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr203:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr204:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr205:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 14)) (.k 0)
private noncomputable def fr206:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr207:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr208:FQ.R:=.eq (.v 15) (.mul 2 (.k 128))
private noncomputable def fr209:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr210:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 128))
private noncomputable def fr211:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 128))
private noncomputable def fr212:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr213:FQ.R:=.eq (.v 5) (.mul 2 (.k 128))
private noncomputable def fr214:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr215:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr216:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr217:FQ.R:=.eq (.v 6) (.mul 2 (.k 128))
private noncomputable def fr218:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4)))
private noncomputable def fr219:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr220:FQ.R:=.le (.v 1) (.k 181)
private noncomputable def fr221:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr222:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 3)
private noncomputable def fr223:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr224:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr225:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr226:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr227:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr228:FQ.R:=.eq (.v 7) (.mul 2 (.k 128))
private noncomputable def fr229:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr230:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr231:FQ.R:=.le (.v 2) (.k 181)
private noncomputable def fr232:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr233:FQ.R:=.eq (.v 8) (.mul 2 (.k 128))
private noncomputable def fr234:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr235:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr236:FQ.R:=.le (.add (.k 181) (.k 1)) (.v 2)
private noncomputable def fr237:FQ.R:=.le (.v 6) (.k 192)
private noncomputable def fr238:FQ.R:=.le (.v 5) (.k 341)
private noncomputable def fr239:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr240:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def fr241:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr242:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr243:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr244:FQ.R:=.eq (.v 14) (.mul 2 (.k 128))
private noncomputable def fr245:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr246:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr247:FQ.R:=.le (.v 7) (.k 341)
private noncomputable def fr248:FQ.R:=.le (.add (.k 192) (.k 1)) (.v 9)
private noncomputable def fr249:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 7)
private noncomputable def fr250:FQ.R:=.eq (.v 15) (.mul 3 (.k 128))
private noncomputable def fr251:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr252:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 128))
private noncomputable def fr253:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 128))
private noncomputable def fr254:FQ.R:=.le (.mul 17 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr255:FQ.R:=.le (.mul 4 (.k 128)) (.v 15)
private noncomputable def fr256:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr257:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18001552 (.sub (.v 0) (.v 1))) (.mul 17697281 (.v 1))) (.mul (-16622502) (.v 2))) (.mul 4173165 (.v 3))) (.mul 9561409 (.sub (.v 4) (.v 5)))) (.mul (-13733973) (.v 6))) (.mul (-2982692) (.sub (.v 7) (.v 5)))) (.mul 444628 (.v 8))) (.mul 249874 (.v 9))) (.mul 2053796 (.v 10))) (.mul 488341 (.v 11))) (.mul 304742 (.v 12))) (.mul 248558 (.v 13))) (.k 0)
private noncomputable def fr258:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18001552 (.sub (.v 0) (.v 1))) (.mul 17697281 (.v 1))) (.mul (-16622502) (.v 2))) (.mul 4173165 (.v 3))) (.mul 9561409 (.sub (.v 4) (.v 5)))) (.mul (-13733973) (.v 6))) (.mul (-2982692) (.sub (.v 7) (.v 5)))) (.mul 444628 (.v 8))) (.mul 16622652 (.v 6))) (.mul 249874 (.v 9))) (.mul 2053796 (.v 10))) (.mul (-5104558) (.v 15))) (.mul 488341 (.v 11))) (.mul 304742 (.v 12))) (.mul 248558 (.v 13))) (.k 0)
private noncomputable def fr259:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18001552 (.sub (.v 0) (.v 1))) (.mul 17697281 (.v 1))) (.mul (-16622502) (.v 2))) (.mul 4173165 (.v 3))) (.mul 9561409 (.sub (.v 4) (.v 5)))) (.mul (-13733973) (.v 6))) (.mul (-2982692) (.sub (.v 7) (.v 5)))) (.mul 444628 (.v 8))) (.mul 16622652 (.v 6))) (.mul 249874 (.v 9))) (.mul 2053796 (.v 10))) (.mul (-5104558) (.v 14))) (.mul 488341 (.v 11))) (.mul 304742 (.v 12))) (.mul 248558 (.v 13))) (.k 0)
private noncomputable def fr260:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr261:FQ.R:=.le (.v 3) (.k 69)
private noncomputable def fr262:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr263:FQ.R:=.le (.add (.v 5) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 6)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 7)) (.v 0))
private noncomputable def fr264:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 128))
private noncomputable def fr266:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 57))
private noncomputable def fr267:FQ.R:=.le (.add (.k 69) (.k 1)) (.v 3)
private noncomputable def fr268:FQ.R:=.le (.v 7) (.k 141)
private noncomputable def fr269:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 7)
private noncomputable def fr270:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr271:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr272:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr273:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 128))
private noncomputable def fr274:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fr275:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def fr276:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fr277:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr278:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def fr279:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def fr280:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def fr281:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr282:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr283:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr284:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 4))
private noncomputable def fr285:FQ.R:=.le (.mul 4 (.add (.k 4) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr286:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr127,fr117],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr126,fr127,fr128],[1,1,1]⟩,⟨[fr126,fr164,fr165],[1,1,1]⟩,⟨[fr126,fr197,fr198],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr2,fr286,fr190,fr48],[2,1,1,3]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr15,fr17,fr116,fr50,fr117,fr118],[4,1,1,1,3,2]⟩,⟨[fr168,fr169,fr170,fr171,fr172,fr173],[12,(-6),1,(-6),2,10]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr192,fr26,fr193,fr194,fr195,fr190,fr196],[7,6,8,2,3,3,12]⟩,⟨[fr192,fr2,fr202,fr203,fr56,fr204],[2,1,1,1,(-3),1]⟩,⟨[fr192,fr17,fr51,fr26,fr194,fr213,fr214],[5,3,3,3,1,(-4),6]⟩,⟨[fr192,fr26,fr193,fr194,fr195,fr190,fr280],[19,6,8,2,3,3,12]⟩,⟨[fr17,fr51,fr26,fr282,fr194,fr213,fr242],[3,2,3,1,1,(-4),6]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr6,fr215,fr216,fr217,fr218,fr219,fr220,fr117],[4,8,28,24,9,8,36,24]⟩,⟨[fr192,fr215,fr216,fr217,fr195,fr190,fr239,fr240],[13,2,6,4,3,3,6,6]⟩,⟨[fr192,fr6,fr215,fr216,fr202,fr217,fr195,fr242],[29,24,7,(-3),3,(-34),12,51]⟩,⟨[fr15,fr17,fr18,fr272,fr273,fr271,fr274,fr120],[28,4,4,12,(-1),4,12,12]⟩,⟨[fr17,fr51,fr6,fr215,fr216,fr217,fr219,fr242],[3,3,5,1,(-1),(-6),1,9]⟩,⟨[fr192,fr51,fr216,fr202,fr217,fr240,fr56,fr204],[3,1,(-1),1,(-2),3,(-5),(-1)]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr6,fr15,fr16,fr17,fr18,fr19,fr20,fr21,fr22],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr26,fr51,fr52,fr53,fr54,fr55,fr56,fr57,fr58],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[fr15,fr16,fr25,fr17,fr140,fr141,fr142,fr143,fr144],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr25,fr17,fr140,fr141,fr142,fr143,fr145],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr25,fr17,fr140,fr141,fr143,fr150,fr151,fr117],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr15,fr16,fr25,fr17,fr140,fr141,fr143,fr150,fr152],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr15,fr16,fr17,fr140,fr141,fr143,fr150,fr151,fr158],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr15,fr16,fr17,fr140,fr141,fr143,fr150,fr151,fr163],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr225,fr226,fr227,fr228,fr229,fr230,fr190,fr231],[14,4,12,8,3,6,6,12]⟩,⟨[fr15,fr16,fr25,fr17,fr140,fr141,fr143,fr150,fr261],[56,24,4,8,8,8,(-4),(-1),20]⟩]
private theorem frk6:FQ.allOk 8 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr15,fr16,fr17,fr140,fr159,fr160,fr161,fr150,fr151,fr162],[14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[fr225,fr232,fr233,fr229,fr234,fr235,fr190,fr236,fr237,fr238],[168,(-44),(-88),9,4,4,84,124,8,164]⟩,⟨[fr225,fr232,fr233,fr229,fr234,fr235,fr190,fr236,fr238,fr243],[168,(-44),(-88),9,4,4,84,124,164,8]⟩,⟨[fr64,fr15,fr262,fr17,fr160,fr263,fr264,fr265,fr266,fr117],[8,8,4,4,12,2,(-6),1,10,8]⟩]
private theorem frk7:FQ.allOk 9 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,770492,10269223,577866,499856,4104118,2340909,10847789,2342107,14284024,1198,(-8523622),973278,667848,479934]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr3,fr5,fr6,fr29,fr8,fr30,fr31,fr60,fr61],[2,770492,973278,667848,7412752,42272308,577866,4104118,13191094,6870074,13191094,1439801,479934,499856,14284024]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr15,fr3,fr64,fr38,fr65,fr29,fr8,fr9,fr66,fr67],[6,2311476,2919834,2003544,44118004,109208332,1733598,25776090,315810,499856,44114410,9581922,72843432,(-11392175),1439802]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr15,fr3,fr64,fr38,fr65,fr29,fr8,fr9,fr68,fr69],[6,2311476,2919834,2003544,44118004,109208332,1733598,25776090,315810,499856,44114410,9581922,72843432,11392175,1439802]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr3,fr4,fr38,fr70,fr29,fr71,fr10,fr72,fr73],[4,1540984,1946556,1335696,25647980,45154092,1155732,999712,8208236,9965716,29299860,18602332,26382188,6595545,959868]⟩,⟨[fr257,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,444628,5118101,304271,249874,2053796,1154793,5422722,1155394,7155857,601,(-4172564),488341,304742,248558]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr3,fr5,fr6,fr29,fr8,fr30,fr31,fr60,fr61],[1,444628,488341,304742,3690188,21162349,304271,2053796,6578717,3465068,6578717,745673,248558,249874,7155857]⟩,⟨[fr257,fr1,fr23,fr24,fr25,fr15,fr3,fr64,fr38,fr65,fr29,fr8,fr9,fr66,fr67],[12,5335536,5860092,3656904,88401764,218554304,3651252,51673572,657648,999496,88394552,18974844,145840044,(-22514455),2982696]⟩,⟨[fr257,fr1,fr23,fr24,fr25,fr15,fr3,fr64,fr38,fr65,fr29,fr8,fr9,fr68,fr69],[12,5335536,5860092,3656904,88401764,218554304,3651252,51673572,657648,999496,88394552,18974844,145840044,22514455,2982696]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr3,fr4,fr38,fr70,fr29,fr71,fr10,fr72,fr73],[4,1778512,1953364,1218968,25923740,44862980,1217084,999496,8215184,9884500,29012152,18738928,26314868,6578713,994232]⟩]
private theorem frk8:FQ.allOk 14 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr23,fr24,fr25,fr15,fr26,fr27,fr3,fr28,fr29,fr8,fr9,fr30,fr31,fr32],[18,6934428,8759502,6010632,133846169,399273275,18792458,12706940,5200794,2446645,38265385,49099628,281039496,(-44594725),4319406,2052059]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr15,fr16,fr27,fr3,fr33,fr8,fr9,fr30,fr31,fr34,fr32],[54,20803284,26278506,18031896,289293536,1292562817,173515635,26772836,15602382,40707724,86237298,901837968,(-143570755),12958218,2446645,6156177]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr3,fr36,fr5,fr6,fr29,fr8,fr30,fr31,fr34,fr37],[6,2311476,2919834,2003544,4743296,44976084,1733598,65345592,12312354,9581922,50601582,24577602,(-29603033),1439802,499856,72843432]⟩,⟨[fr0,fr1,fr23,fr24,fr25,fr2,fr15,fr26,fr3,fr36,fr38,fr9,fr30,fr31,fr39,fr40],[2,770492,973278,667848,3055424,3123394,20308586,3193974,577866,2499280,6595547,29279704,(-4630485),479934,2491429,249928]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr15,fr3,fr36,fr5,fr6,fr8,fr9,fr30,fr31,fr41],[2,770492,973278,667848,3747722,8121954,11700854,577866,7497840,4104118,13191094,13191094,9285464,(-4630485),479934,249928]⟩,⟨[fr0,fr1,fr23,fr24,fr15,fr27,fr3,fr5,fr38,fr7,fr8,fr9,fr30,fr31,fr42,fr43],[2,770492,973278,667848,12954302,2396,577866,388092,3716026,3120998,1319022,21784260,(-4630485),479934,3747722,249928]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr36,fr44,fr38,fr30,fr31,fr39,fr45,fr46,fr47,fr48,fr49],[122,47000012,59369958,40738728,35249826,1416089360,1587403535,402328367,(-354700064),29275974,151977169,17701117,190741556,4911018,2028387982,1136769141]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr36,fr38,fr29,fr30,fr31,fr39,fr45,fr46,fr47,fr48,fr50],[254,97852484,123606306,84816696,73388982,5030092320,837634469,3174807070,(-1389049123),60951618,316411483,62876154,1958498192,62270596,1048230204,417745858]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr3,fr36,fr5,fr6,fr29,fr8,fr30,fr31,fr45,fr59],[2,770492,973278,667848,1164552,21778212,577866,19994240,4104118,3193974,16867194,8192534,(-4808399),479934,249928,711656]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr3,fr5,fr6,fr29,fr8,fr30,fr31,fr34,fr45,fr62],[54,20803284,26278506,18031896,41440024,1007890764,15602382,110811186,86237298,455414238,221198418,40124267,12958218,3998848,749784,580612488]⟩,⟨[fr0,fr1,fr23,fr24,fr35,fr2,fr3,fr36,fr5,fr6,fr29,fr8,fr9,fr30,fr31,fr63],[2,770492,973278,667848,5451456,11416780,577866,17494960,4104118,3193974,8293386,8192534,4286904,(-4630485),479934,249928]⟩,⟨[fr82,fr23,fr24,fr35,fr2,fr17,fr79,fr4,fr38,fr83,fr84,fr85,fr86,fr30,fr69,fr87],[6,2919834,2003544,110093576,38903038,12550426,14284024,1499568,12312354,14948574,2311476,79378214,27672116,748397,1439802,53857306]⟩,⟨[fr82,fr23,fr24,fr35,fr2,fr16,fr17,fr79,fr4,fr38,fr83,fr84,fr88,fr89,fr90,fr91],[6,2919834,2003544,56900552,92760344,27672116,12550426,14284024,1499568,12312354,14948574,2311476,28336398,25520908,3571009,1439802]⟩,⟨[fr82,fr1,fr2,fr3,fr4,fr5,fr6,fr70,fr7,fr111,fr112,fr113,fr114,fr109,fr48,fr115],[1,385246,3963558,288933,249928,2052059,7142012,649,13736910,(-4261761),5107979,486639,333924,239967,16626131,7141363]⟩,⟨[fr82,fr1,fr35,fr2,fr3,fr4,fr5,fr111,fr112,fr113,fr114,fr109,fr48,fr119,fr120,fr121],[1,385246,13736910,17701117,288933,249928,2052059,9475149,5107979,486639,333924,239967,16626131,6595547,6595547,13737559]⟩,⟨[fr82,fr1,fr35,fr17,fr79,fr4,fr5,fr44,fr96,fr112,fr113,fr114,fr109,fr48,fr120,fr122],[3,1155738,14282077,5526816,6393615,749784,6156177,26928653,748397,15323937,1459917,1001772,719901,21310345,19786641,32544114]⟩,⟨[fr82,fr1,fr35,fr2,fr3,fr4,fr70,fr123,fr111,fr112,fr113,fr114,fr109,fr48,fr124,fr125],[1,385246,13736910,3963558,288933,249928,7142012,6595547,2879602,5107979,486639,333924,239967,16626131,13737559,2052059]⟩,⟨[fr82,fr1,fr35,fr2,fr17,fr79,fr4,fr5,fr96,fr112,fr113,fr114,fr109,fr129,fr120,fr130],[3,1155738,14282077,32544114,5526816,6393615,749784,6156177,748397,15323937,1459917,1001772,719901,21310345,19786641,26928653]⟩,⟨[fr82,fr1,fr23,fr24,fr35,fr2,fr17,fr79,fr4,fr5,fr112,fr154,fr155,fr48,fr120,fr166],[6,2311476,2919834,2003544,28564154,65088228,12550426,14284024,1499568,12312354,30647874,748397,1439802,42620690,39573282,53857306]⟩,⟨[fr82,fr23,fr24,fr35,fr2,fr3,fr38,fr244,fr245,fr177,fr39,fr48,fr222,fr246,fr247,fr224],[2,973278,667848,27473820,35402234,577866,6595547,9445466,(-770492),479934,2491429,33252262,8524820,18950298,5759204,499856]⟩,⟨[fr257,fr1,fr23,fr24,fr25,fr15,fr26,fr27,fr3,fr28,fr29,fr8,fr9,fr30,fr31,fr32],[36,16006608,17580276,10970712,268745338,799932244,37251538,25425832,10953756,4887872,77142752,97878946,562720836,(-88410149),8948088,4107592]⟩,⟨[fr257,fr1,fr23,fr24,fr25,fr15,fr16,fr27,fr3,fr33,fr8,fr9,fr30,fr31,fr34,fr32],[108,48019824,52740828,32912136,579029188,2587905860,348737184,53023132,32861268,81908828,170773596,1805471436,(-284781935),26844264,4887872,12322776]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr3,fr36,fr5,fr6,fr29,fr8,fr30,fr31,fr34,fr37],[6,2667768,2930046,1828452,4649948,45058608,1825626,65423802,12322776,9487422,50775288,24479862,(-29487233),1491348,499748,72920022]⟩,⟨[fr257,fr1,fr23,fr24,fr25,fr2,fr15,fr26,fr3,fr36,fr38,fr9,fr30,fr31,fr39,fr40],[4,1778512,1953364,1218968,6171156,6183840,40731648,6324948,1217084,4997480,13157434,58608308,(-9170645),994232,4942250,499748]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr15,fr3,fr36,fr5,fr6,fr8,fr9,fr30,fr31,fr41],[4,1778512,1953364,1218968,7493816,16178800,23396664,1217084,14992440,8215184,26314868,26314868,18628468,(-9170645),994232,499748]⟩,⟨[fr257,fr1,fr23,fr24,fr15,fr27,fr3,fr5,fr38,fr7,fr8,fr9,fr30,fr31,fr42,fr43],[4,1778512,1953364,1218968,26026232,4808,1217084,784710,7430474,6179032,2637444,43620676,(-9170645),994232,7493816,499748]⟩,⟨[fr257,fr1,fr23,fr24,fr3,fr36,fr44,fr38,fr30,fr31,fr39,fr45,fr46,fr47,fr48,fr49],[122,54244616,59577602,37178524,37121062,1415782480,1587058301,401301737,(-351459919),30324076,150738625,17697281,188822306,4909934,2027945244,1138400447]⟩,⟨[fr257,fr1,fr23,fr24,fr3,fr36,fr38,fr29,fr30,fr31,fr39,fr45,fr46,fr47,fr48,fr50],[254,112935512,124038614,77404468,77284834,5029000640,835497059,3174116602,(-1382161758),63133732,313832875,62862508,1954162802,62257020,1047998906,413743958]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr3,fr36,fr5,fr6,fr29,fr8,fr30,fr31,fr45,fr59],[1,444628,488341,304742,566763,10917515,304271,9994960,2053796,1581237,8462548,4079977,(-2377752),248558,124937,340363]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr3,fr5,fr6,fr29,fr8,fr30,fr31,fr34,fr45,fr62],[27,12004956,13185207,8228034,20300081,504667065,8215317,55452492,42693399,228488796,110159379,20757856,6711066,1998992,374811,290658999]⟩,⟨[fr257,fr1,fr23,fr24,fr35,fr2,fr3,fr36,fr5,fr6,fr29,fr8,fr9,fr30,fr31,fr63],[4,1778512,1953364,1218968,10900560,22767016,1217084,34982360,8215184,6324948,16583176,16319908,8633508,(-9170645),994232,499748]⟩,⟨[fr259,fr23,fr24,fr2,fr17,fr79,fr4,fr5,fr38,fr83,fr84,fr85,fr86,fr30,fr69,fr87],[12,5860092,3656904,57244456,24972176,28623428,2998488,10329332,14316220,50312164,5335536,159216904,34664148,1792219,2982696,107568032]⟩]
private theorem frk9:FQ.allOk 15 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr259,fr23,fr24,fr2,fr17,fr4,fr38,fr83,fr84,fr85,fr86,fr260,fr88,fr89,fr90,fr91],[8,3906728,2437936,142729720,11877546,1998992,16430368,19769000,3557024,11118996,55964160,14311714,48398436,18543014,7155865,1988464]⟩,⟨[fr259,fr1,fr25,fr2,fr17,fr79,fr4,fr5,fr6,fr123,fr96,fr135,fr112,fr113,fr114,fr109],[6,2667768,17332074,32534232,10693869,12519495,1499244,12322776,25607574,32539938,1792219,21244078,30627348,2930046,1828452,1491348]⟩,⟨[fr259,fr1,fr23,fr24,fr25,fr2,fr3,fr4,fr5,fr86,fr112,fr154,fr155,fr166,fr120,fr268],[4,1778512,1953364,1218968,3004,137279132,1217084,999496,8215184,66490008,20418232,(-4173165),994232,54938296,26314868,28623428]⟩,⟨[fr259,fr1,fr23,fr24,fr25,fr15,fr17,fr79,fr4,fr5,fr86,fr112,fr154,fr155,fr120,fr269],[4,1778512,1953364,1218968,1153480,53787820,26252064,27469148,999496,8215184,10401236,20418232,9561409,994232,26314868,53784016]⟩,⟨[fr259,fr1,fr23,fr15,fr17,fr79,fr4,fr5,fr112,fr178,fr13,fr179,fr271,fr120,fr274,fr158],[3,1333884,1465023,22138702,17088739,18001552,749622,6161388,15313674,(-2263369),914226,745674,37737703,19736151,32537085,8666037]⟩,⟨[fr259,fr23,fr24,fr2,fr3,fr38,fr244,fr245,fr177,fr39,fr48,fr222,fr158,fr246,fr247,fr224],[2,976682,609484,35394562,608542,6578717,9319860,(-889256),497116,2471125,33245004,8346330,5777358,19122818,5965384,499748]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr74,fr23,fr24,fr35,fr2,fr16,fr3,fr4,fr5,fr28,fr6,fr33,fr70,fr75,fr76,fr77,fr78],[2,973278,667848,27473819,41179338,33252261,577866,499855,4104118,1,1092945,1,14284036,770492,16936714,479934,13191090]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr75,fr76,fr80,fr77,fr81],[15,7299585,5008860,206053650,81934611,34140622,47808224,58304718,62638713,3748920,30780885,32977735,5778690,90730923,4536804,3599505,80785959]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr75,fr76,fr30,fr69,fr81],[15,7299585,5008860,206053650,81934611,34140622,47808224,58304718,62638713,3748920,30780885,32977735,5778690,90730923,15335319,3599505,80785959]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr16,fr3,fr28,fr38,fr83,fr33,fr75,fr92,fr89,fr93,fr94,fr31],[2,973278,667848,25227760,49175814,29269116,577866,499856,4104118,3483290,499856,770492,9445466,1746204,20282296,3130917,479934]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr3,fr28,fr38,fr83,fr33,fr75,fr86,fr92,fr89,fr93,fr95,fr69],[2,973278,667848,54496876,49175814,577866,499856,4104118,3483290,499856,770492,29269116,9445466,1746204,20282296,3130917,479934]⟩,⟨[fr82,fr1,fr35,fr2,fr17,fr79,fr4,fr38,fr83,fr85,fr86,fr96,fr12,fr97,fr101,fr99,fr102],[6,2311476,110093576,38903038,11053632,12787230,1499568,12312354,14948574,77066738,27672116,1496794,2919834,2003544,26928653,1439802,26928653]⟩,⟨[fr82,fr1,fr35,fr2,fr17,fr79,fr4,fr38,fr83,fr85,fr86,fr96,fr106,fr104,fr13,fr105,fr102],[6,2311476,110093576,38903038,11053632,12787230,1499568,12312354,14948574,77066738,27672116,1496794,26928653,2919834,2003544,1439802,26928653]⟩,⟨[fr82,fr1,fr35,fr2,fr17,fr79,fr4,fr38,fr83,fr85,fr86,fr96,fr110,fr104,fr108,fr109,fr102],[6,2311476,110093576,38903038,11053632,12787230,1499568,12312354,14948574,77066738,27672116,1496794,26928653,2919834,2003544,1439802,26928653]⟩,⟨[fr82,fr35,fr2,fr17,fr79,fr4,fr38,fr83,fr7,fr84,fr96,fr135,fr136,fr137,fr138,fr139,fr102],[3,34032170,16122770,5526816,6393615,749784,6156177,295727,7178560,1155738,748397,10507309,1459917,1001772,4317369,719901,4621392]⟩,⟨[fr74,fr1,fr24,fr35,fr15,fr17,fr4,fr5,fr38,fr33,fr76,fr146,fr147,fr148,fr66,fr12,fr149],[8,3081968,2671392,73915180,19303490,69648736,1999424,2622491,13793981,8392138,47880644,35980100,6431966,(-44372238),9465230,3893112,1919736]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr3,fr4,fr5,fr6,fr33,fr148,fr153,fr154,fr155,fr122,fr156,fr157],[2,770492,973278,667848,27473820,577866,499856,4104118,86565692,33252262,14284024,38784006,(-2131205),479934,35402234,41759142,47536286]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr2,fr15,fr17,fr79,fr4,fr64,fr76,fr148,fr154,fr155,fr125,fr167],[5,1926230,2433195,1669620,68684550,27311537,387629,19434906,20879571,1249640,32977735,28317411,(-26928653),5111773,1199835,10260295,26928653]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr2,fr3,fr4,fr5,fr148,fr153,fr154,fr155,fr129,fr174,fr120,fr175],[2,770492,973278,667848,27473820,35402234,577866,499856,4104118,14284024,38784006,(-2131205),479934,33252262,14284024,13191094,41759142]⟩,⟨[fr74,fr1,fr35,fr2,fr15,fr17,fr4,fr5,fr38,fr33,fr76,fr146,fr148,fr176,fr12,fr97,fr177],[10,3852460,95609958,12863932,12873422,80628954,2499280,5690101,14830489,12098164,56634822,41759142,(-53857306),10223546,4866390,3339240,2399670]⟩,⟨[fr74,fr1,fr23,fr35,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr148,fr178,fr13,fr179,fr180],[6,2311476,2919834,137044534,57354708,51897134,34246502,35980100,1499568,12312354,13191094,99528582,(-65088228),11596435,2003544,1439802,54623074]⟩,⟨[fr74,fr1,fr23,fr35,fr2,fr17,fr79,fr4,fr5,fr6,fr33,fr76,fr148,fr178,fr13,fr179,fr181],[1,385246,486639,9834584,7803703,3106516,3395449,249928,2052059,2537458,3044335,980691,(-3044335),632122,333924,239967,3902326]⟩,⟨[fr74,fr1,fr24,fr35,fr16,fr3,fr28,fr83,fr33,fr182,fr148,fr183,fr153,fr184,fr12,fr31,fr32],[162,62409852,54095688,1388225983,427737212,46807146,22019805,290659683,197711207,722790977,2085024184,444331280,2106377058,(-401352525),78835518,38874654,18468531]⟩,⟨[fr74,fr1,fr24,fr15,fr16,fr3,fr38,fr148,fr153,fr184,fr12,fr31,fr39,fr185,fr186,fr187,fr188],[30,11557380,10017720,2966381166,2987089346,8667990,98933205,1632113130,3417465630,(-641961255),14599170,7199010,37371435,544044200,478075750,60999318,114500796]⟩,⟨[fr74,fr1,fr24,fr27,fr38,fr182,fr148,fr153,fr184,fr12,fr31,fr39,fr186,fr187,fr189,fr48,fr190],[538,207262348,179651112,3159181052,1774202143,363284504,1816073358,4927101402,(-945108505),261811782,129102246,670194401,3513586538,37181436,60098392,5431271940,155445954]⟩,⟨[fr74,fr1,fr24,fr35,fr27,fr3,fr38,fr182,fr148,fr153,fr184,fr12,fr31,fr39,fr189,fr48,fr191],[2,770492,667848,20513963,6595547,15100529,6595547,6959857,14284024,10944578,(-2131205),973278,479934,2491429,499856,33252262,14522663]⟩,⟨[fr74,fr1,fr24,fr35,fr2,fr3,fr5,fr148,fr183,fr153,fr184,fr12,fr31,fr187,fr129,fr174,fr120],[6,2311476,2003544,82421460,22959512,1733598,12312354,21087170,51756262,72822214,(-13891455),2919834,1439802,749784,(-107268262),13589330,39573282]⟩,⟨[fr74,fr1,fr24,fr35,fr2,fr3,fr38,fr182,fr199,fr153,fr184,fr12,fr31,fr39,fr200,fr48,fr201],[30,11557380,10017720,238140754,46850910,8667990,98933205,12496400,87839112,454610218,(-69457275),14599170,7199010,37371435,3748920,573762330,135748722]⟩,⟨[fr74,fr1,fr24,fr35,fr15,fr3,fr38,fr86,fr182,fr148,fr153,fr184,fr12,fr31,fr39,fr205,fr206],[6,2311476,2003544,39467708,10956,1733598,19786641,99767742,58161172,157403754,112810694,(-21389295),2919834,1439802,7474287,24577602,1499568]⟩,⟨[fr74,fr1,fr24,fr15,fr16,fr3,fr38,fr86,fr182,fr148,fr153,fr184,fr12,fr31,fr39,fr205,fr206],[6,2311476,2003544,10956,39467708,1733598,19786641,60300034,58161172,157403754,112810694,(-21389295),2919834,1439802,7474287,24577602,1499568]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr16,fr3,fr28,fr83,fr33,fr182,fr148,fr183,fr153,fr95,fr67,fr32],[162,62409852,78835518,54095688,1388225983,427737212,46807146,22019805,290659683,197711207,722790977,2085024184,444331280,2106377058,401352525,38874654,18468531]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr15,fr27,fr3,fr38,fr148,fr183,fr153,fr95,fr67,fr39,fr186,fr187],[6,2311476,2919834,2003544,36502436,38389726,9370182,1733598,19786641,21087170,28796750,72822214,13891455,1439802,7474287,22959512,749784]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr2,fr3,fr5,fr38,fr83,fr148,fr183,fr199,fr153,fr95,fr67,fr200],[6,2311476,2919834,2003544,83827810,9370182,1733598,2153092,10159262,19254758,(-7497840),23874427,14292505,72822214,13891455,1439802,749784]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr15,fr3,fr38,fr86,fr182,fr148,fr153,fr95,fr67,fr39,fr205,fr206],[6,2311476,2919834,2003544,39467708,10956,1733598,19786641,99767742,58161172,157403754,112810694,21389295,1439802,7474287,24577602,1499568]⟩,⟨[fr74,fr1,fr23,fr24,fr15,fr16,fr3,fr38,fr86,fr182,fr148,fr153,fr95,fr67,fr39,fr205,fr206],[6,2311476,2919834,2003544,10956,39467708,1733598,19786641,60300034,58161172,157403754,112810694,21389295,1439802,7474287,24577602,1499568]⟩,⟨[fr74,fr1,fr23,fr24,fr35,fr3,fr5,fr28,fr38,fr33,fr86,fr182,fr148,fr183,fr153,fr69,fr207],[6,2311476,2919834,2003544,72958060,1733598,4067469,1499568,8244885,7694504,7321730,15285562,39661750,21185138,48829126,1439802,9392751]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr15,fr17,fr4,fr5,fr38,fr33,fr146,fr148,fr208,fr209,fr177,fr210],[10,4866390,3339240,95609958,12863932,12873422,80628954,2499280,5690101,14830489,12098164,41759142,(-53857306),(-60487282),(-3852460),2399670,10223546]⟩,⟨[fr74,fr24,fr35,fr2,fr15,fr17,fr4,fr5,fr38,fr33,fr146,fr148,fr208,fr209,fr177,fr211,fr12],[10,3339240,95609958,12863932,12873422,80628954,2499280,5690101,14830489,12098164,41759142,(-53857306),(-60487282),(-3852460),2399670,10223546,4866390]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr74,fr23,fr24,fr35,fr16,fr3,fr28,fr83,fr33,fr182,fr148,fr183,fr208,fr209,fr177,fr212,fr32],[162,78835518,54095688,1388225983,427737212,46807146,22019805,290659683,197711207,722790977,2085024184,444331280,2043967206,(-62409852),38874654,401352525,18468531]⟩,⟨[fr74,fr23,fr24,fr35,fr38,fr148,fr208,fr209,fr177,fr212,fr39,fr185,fr187,fr221,fr48,fr190,fr122],[2,973278,667848,19281286,6595547,13390212,36225890,(-770492),479934,4630485,2491429,10890932,249928,19083466,33252262,577866,25483124]⟩,⟨[fr74,fr23,fr24,fr35,fr3,fr38,fr148,fr208,fr209,fr177,fr212,fr39,fr185,fr187,fr221,fr48,fr191],[2,973278,667848,19281286,25483124,6595547,13390212,36225890,(-770492),479934,4630485,2491429,10890932,249928,19083466,33252262,24905258]⟩,⟨[fr74,fr23,fr24,fr35,fr3,fr38,fr148,fr208,fr209,fr177,fr212,fr39,fr186,fr187,fr48,fr222,fr223],[164,79808796,54763536,1944815776,47385012,540834854,771862952,2318254116,(-63180344),39354588,113406739,204297178,154018732,61784422,2572666752,2716785164,82580652]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr27,fr3,fr38,fr148,fr208,fr209,fr177,fr39,fr186,fr48,fr222,fr224],[6,2919834,2003544,33002456,56787698,32141392,1733598,19786641,(-7431890),13472618,(-2311476),1439802,7474287,24709502,75047284,25574460,1499568]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr3,fr5,fr148,fr183,fr208,fr209,fr177,fr212,fr187,fr129,fr174,fr120],[6,2919834,2003544,82421460,22959512,1733598,12312354,21087170,51756262,70510738,(-2311476),1439802,13891455,749784,(-107268262),13589330,39573282]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr3,fr38,fr148,fr199,fr208,fr209,fr177,fr39,fr200,fr48,fr222,fr241],[10,4866390,3339240,131613698,108226670,2889330,32977735,(-12496400),13257044,75262706,(-3852460),2399670,12457145,1249640,191254110,92609700,29226914]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr3,fr38,fr182,fr148,fr208,fr209,fr177,fr39,fr48,fr222,fr248,fr249],[2,973278,667848,21157054,16451936,577866,6595547,6316766,18950298,22078998,(-770492),479934,2491429,33252262,8524820,499856,13191094]⟩,⟨[fr74,fr23,fr24,fr35,fr15,fr3,fr38,fr86,fr182,fr148,fr208,fr209,fr177,fr212,fr39,fr205,fr206],[6,2919834,2003544,39467708,10956,1733598,19786641,99767742,58161172,157403754,110499218,(-2311476),1439802,21389295,7474287,24577602,1499568]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr15,fr17,fr4,fr5,fr38,fr33,fr146,fr148,fr250,fr251,fr177,fr252],[30,14599170,10017720,286829874,38591796,38620266,241886862,7497840,17070303,44491467,36294492,125277426,(-161571918),(-177609386),3852460,7199010,30670638]⟩,⟨[fr74,fr35,fr2,fr15,fr17,fr4,fr5,fr38,fr33,fr146,fr148,fr250,fr251,fr177,fr253,fr12,fr97],[30,286829874,38591796,38620266,241886862,7497840,17070303,44491467,36294492,125277426,(-161571918),(-177609386),3852460,7199010,30670638,14599170,10017720]⟩,⟨[fr74,fr23,fr24,fr35,fr3,fr5,fr28,fr38,fr33,fr86,fr182,fr148,fr183,fr250,fr251,fr177,fr254],[6,2919834,2003544,72958060,1733598,4067469,1499568,8244885,7694504,7321730,15285562,39661750,21185138,47288142,770492,1439802,9392751]⟩,⟨[fr74,fr23,fr24,fr35,fr2,fr17,fr4,fr5,fr38,fr33,fr182,fr146,fr148,fr183,fr255,fr256,fr177],[21,10219419,7012404,225544814,109030017,83443017,5248488,17742252,25350987,29268171,18174991,44755305,(-19498503),35214840,4429411,8090166,5039307]⟩,⟨[fr258,fr23,fr24,fr2,fr16,fr3,fr4,fr5,fr28,fr6,fr33,fr70,fr75,fr76,fr86,fr77,fr78],[1,488341,304742,20585169,13733821,304271,249873,2053796,1,577155,1,7155869,444628,8497496,2888680,248558,6578713]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr75,fr76,fr80,fr77,fr81],[60,29300460,18284520,173320740,328037604,136964908,191129756,232428912,250685172,14992440,123227760,131574340,26677680,365812392,18004671,14913480,322704096]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr75,fr76,fr30,fr69,fr81],[60,29300460,18284520,173320740,328037604,136964908,191129756,232428912,250685172,14992440,123227760,131574340,26677680,365812392,62745111,14913480,322704096]⟩,⟨[fr258,fr23,fr24,fr2,fr16,fr3,fr28,fr38,fr83,fr33,fr75,fr86,fr92,fr89,fr93,fr94,fr31],[4,1953364,1218968,98409248,42373124,1217084,999496,8215184,6886012,999496,1778512,16231376,18639720,3677164,40617380,6172157,994232]⟩,⟨[fr258,fr23,fr24,fr2,fr16,fr3,fr28,fr38,fr83,fr33,fr75,fr86,fr92,fr89,fr93,fr95,fr69],[4,1953364,1218968,98409248,42373124,1217084,999496,8215184,6886012,999496,1778512,16231376,18639720,3677164,40617380,6172157,994232]⟩,⟨[fr259,fr1,fr2,fr17,fr79,fr4,fr5,fr38,fr83,fr85,fr86,fr96,fr12,fr97,fr101,fr99,fr102],[6,2667768,28622228,10693869,12519495,1499244,5164666,7158110,25156082,76940684,17332074,1792219,2930046,1828452,26892008,1491348,26892008]⟩,⟨[fr259,fr1,fr2,fr17,fr79,fr4,fr5,fr38,fr83,fr85,fr86,fr96,fr106,fr104,fr13,fr105,fr102],[6,2667768,28622228,10693869,12519495,1499244,5164666,7158110,25156082,76940684,17332074,1792219,26892008,2930046,1828452,1491348,26892008]⟩,⟨[fr259,fr1,fr2,fr17,fr79,fr4,fr5,fr38,fr83,fr85,fr86,fr96,fr110,fr104,fr108,fr109,fr102],[6,2667768,28622228,10693869,12519495,1499244,5164666,7158110,25156082,76940684,17332074,1792219,26892008,2930046,1828452,1491348,26892008]⟩,⟨[fr259,fr25,fr2,fr17,fr79,fr4,fr5,fr38,fr123,fr84,fr96,fr135,fr136,fr137,fr138,fr139,fr102],[6,17332074,32534232,10693869,12519495,1499244,6661479,5661297,14074854,2667768,1792219,21244078,2930046,1828452,8970588,1491348,9232542]⟩,⟨[fr258,fr1,fr24,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr86,fr147,fr148,fr66,fr12,fr149],[12,5335536,3656904,195752688,54937896,79909672,83560924,2998488,24645552,26314868,101250832,34664148,83559724,(-81252764),29260967,5860092,2982696]⟩,⟨[fr258,fr1,fr23,fr24,fr16,fr27,fr3,fr4,fr38,fr33,fr76,fr86,fr148,fr154,fr155,fr267,fr122],[24,10671072,11720184,7313808,309842752,59175604,7302504,5996976,49291104,19769000,35379816,69328296,(-78944604),37632303,5965392,250685172,803905792]⟩,⟨[fr258,fr1,fr23,fr24,fr25,fr2,fr15,fr17,fr79,fr4,fr64,fr76,fr148,fr154,fr155,fr125,fr167],[20,8892560,9766820,6094840,57773580,109345868,1796856,77476304,83561724,4997480,131574340,113044904,(-107568032),20915037,4971160,41075920,107568032]⟩,⟨[fr258,fr1,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr148,fr176,fr12,fr97,fr177],[60,26677680,173320740,328037604,136964908,191129756,232428912,250685172,14992440,123227760,131574340,339134712,(-322704096),62745111,29300460,18284520,14913480]⟩,⟨[fr258,fr1,fr23,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr86,fr148,fr178,fr13,fr179,fr270],[12,5335536,5860092,195752688,138497620,79909672,83560924,2998488,24645552,26314868,268370280,34664148,(-164812488),29260967,3656904,2982696,167119448]⟩,⟨[fr258,fr1,fr23,fr25,fr2,fr3,fr4,fr5,fr148,fr153,fr178,fr13,fr179,fr271,fr48,fr120,fr157],[4,1778512,1953364,11554716,70789124,1217084,999496,8215184,28623428,77665088,(-4173165),1218968,994232,83561724,66490008,26314868,28623428]⟩,⟨[fr258,fr1,fr23,fr25,fr2,fr3,fr4,fr5,fr76,fr148,fr178,fr13,fr179,fr48,fr120,fr275,fr276],[8,3557024,3906728,23109432,141578248,2434168,1998992,16430368,11793272,(-26314868),12544101,2437936,1988464,132980016,52629736,26314868,83561724]⟩,⟨[fr258,fr1,fr23,fr25,fr2,fr15,fr17,fr79,fr4,fr64,fr76,fr148,fr178,fr13,fr179,fr125,fr167],[20,8892560,9766820,57773580,109345868,1796856,77476304,83561724,4997480,131574340,113044904,(-107568032),20915037,6094840,4971160,41075920,107568032]⟩,⟨[fr258,fr1,fr23,fr2,fr17,fr79,fr4,fr5,fr76,fr86,fr148,fr178,fr13,fr179,fr129,fr174,fr120],[20,8892560,9766820,167119448,77476304,83561724,4997480,41075920,113044904,57773580,(-107568032),20915037,6094840,4971160,(-59570436),(-107568032),131574340]⟩,⟨[fr258,fr1,fr24,fr25,fr2,fr3,fr28,fr33,fr86,fr182,fr148,fr183,fr153,fr184,fr12,fr31,fr32],[108,48019824,32912136,1575892,582841032,32861268,14663616,195757892,933749684,547070748,1521731848,166430660,1406472968,(-265230447),52740828,26844264,12322776]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr258,fr1,fr24,fr35,fr15,fr27,fr3,fr38,fr148,fr183,fr153,fr184,fr12,fr31,fr39,fr187,fr277],[4,1778512,1218968,34292764,132708824,6183840,1217084,13157434,(-1186360),49799708,18045512,(-9170645),1953364,994232,4942250,499748,45847480]⟩,⟨[fr258,fr1,fr24,fr3,fr38,fr86,fr148,fr153,fr184,fr12,fr31,fr39,fr185,fr187,fr201,fr48,fr278],[124,55133872,37788008,37729604,407880454,87370024,1801896984,4236759160,(-672661655),60554284,30821192,153209750,1258603444,54329354,987777272,1973820224,77674332]⟩,⟨[fr258,fr1,fr24,fr25,fr2,fr3,fr38,fr148,fr153,fr184,fr12,fr31,fr39,fr185,fr201,fr48,fr279],[4,1778512,1218968,37869584,70789124,1217084,13157434,14311714,49041660,(-4173165),1953364,994232,4942250,14311714,40626582,66490008,999496]⟩,⟨[fr258,fr1,fr24,fr2,fr3,fr5,fr86,fr148,fr153,fr184,fr12,fr31,fr187,fr201,fr129,fr174,fr120],[4,1778512,1218968,164906068,1217084,8215184,115106360,48613348,117644928,(-9170645),1953364,994232,499748,103551644,(-48616352),43615868,26314868]⟩,⟨[fr258,fr1,fr24,fr2,fr3,fr38,fr182,fr148,fr153,fr184,fr12,fr31,fr39,fr281,fr200,fr48,fr201],[36,16006608,10970712,170204600,10953756,118416906,190817364,527474772,475444176,(-82535805),17580276,8948088,44480250,57275020,4497732,745639732,56924532]⟩,⟨[fr258,fr1,fr24,fr25,fr2,fr3,fr38,fr86,fr182,fr148,fr153,fr184,fr12,fr31,fr39,fr205,fr206],[12,5335536,3656904,120328892,162576,3651252,39472302,199470024,116235524,314739288,225791176,(-42504375),5860092,2982696,14826750,48959724,2998488]⟩,⟨[fr258,fr1,fr23,fr24,fr25,fr2,fr3,fr28,fr33,fr86,fr182,fr148,fr183,fr153,fr95,fr67,fr32],[108,48019824,52740828,32912136,1575892,582841032,32861268,14663616,195757892,933749684,547070748,1521731848,166430660,1406472968,265230447,26844264,12322776]⟩,⟨[fr258,fr1,fr23,fr24,fr25,fr2,fr15,fr3,fr38,fr148,fr183,fr153,fr95,fr67,fr39,fr185,fr187],[12,5335536,5860092,3656904,7368188,73143440,105552712,3651252,39472302,42288400,76255684,145831496,27511935,2982696,14826750,27295960,1499244]⟩,⟨[fr258,fr1,fr23,fr24,fr2,fr3,fr38,fr83,fr86,fr148,fr183,fr199,fr153,fr95,fr67,fr39,fr200],[12,5335536,5860092,3656904,50526748,3651252,35962992,7018620,31975228,(-14992440),47615264,28640420,145831496,27511935,2982696,11317440,1499244]⟩,⟨[fr258,fr1,fr23,fr24,fr25,fr2,fr3,fr38,fr86,fr182,fr148,fr153,fr95,fr67,fr39,fr205,fr206],[12,5335536,5860092,3656904,120328892,162576,3651252,39472302,199470024,116235524,314739288,225791176,42504375,2982696,14826750,48959724,2998488]⟩,⟨[fr258,fr1,fr23,fr24,fr25,fr15,fr3,fr28,fr38,fr33,fr86,fr182,fr148,fr183,fr153,fr69,fr207],[12,5335536,5860092,3656904,53525236,32452896,3651252,2998488,24645552,9884500,9323908,25186508,68673512,53178628,97855688,2982696,18516471]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr148,fr208,fr209,fr177,fr210],[60,29300460,18284520,173320740,328037604,136964908,191129756,232428912,250685172,14992440,123227760,131574340,(-322704096),(-365812392),(-26677680),14913480,62745111]⟩,⟨[fr258,fr24,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr148,fr208,fr209,fr177,fr211,fr12],[60,18284520,173320740,328037604,136964908,191129756,232428912,250685172,14992440,123227760,131574340,(-322704096),(-365812392),(-26677680),14913480,62745111,29300460]⟩,⟨[fr258,fr23,fr24,fr16,fr3,fr28,fr33,fr182,fr148,fr183,fr208,fr209,fr177,fr212,fr32,fr283,fr246],[108,52740828,32912136,350908652,32861268,14663616,195757892,498500662,1376021590,312140918,1261312972,(-48019824),26844264,265230447,12322776,886755490,741045232]⟩,⟨[fr258,fr23,fr24,fr25,fr3,fr28,fr86,fr182,fr148,fr208,fr209,fr177,fr212,fr32,fr241,fr48,fr120],[108,52740828,32912136,1328345516,32861268,14663616,155150760,537295004,1688162508,1730417440,(-48019824),26844264,265230447,12322776,557946444,1640079456,587273676]⟩,⟨[fr258,fr23,fr24,fr25,fr3,fr64,fr86,fr182,fr148,fr208,fr209,fr177,fr212,fr32,fr48,fr167,fr284],[12,5860092,3656904,78512636,3651252,107614188,62899614,91755662,265779564,220455640,(-5335536),2982696,42504375,2998488,136570410,24479862,29327232]⟩,⟨[fr258,fr23,fr24,fr25,fr3,fr28,fr64,fr86,fr182,fr148,fr208,fr209,fr177,fr212,fr48,fr167,fr285],[12,5860092,3656904,53525236,3651252,2998488,29653500,35913222,51775822,121852140,92520152,(-5335536),2982696,18516471,163556802,36473814,24645552]⟩,⟨[fr258,fr23,fr24,fr3,fr38,fr148,fr208,fr209,fr177,fr212,fr39,fr186,fr187,fr283,fr246,fr48,fr223],[12,5860092,3656904,3651252,39472302,86857742,229634644,(-5335536),2982696,30088535,14826750,69288702,1756904,173241552,286336778,130181322,515320]⟩,⟨[fr258,fr23,fr24,fr27,fr3,fr38,fr148,fr208,fr209,fr177,fr212,fr39,fr186,fr283,fr246,fr48,fr224],[4,1953364,1218968,42165696,1217084,13157434,(-6771134),5097452,(-1778512),994232,4173165,4942250,35394562,82343840,59721878,31095446,999496]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr3,fr38,fr148,fr208,fr209,fr177,fr212,fr39,fr185,fr187,fr241,fr48],[4,1953364,1218968,27874624,49799708,1217084,13157434,26805414,72250548,(-1778512),994232,9170645,4942250,21807934,499748,38127842,66490008]⟩,⟨[fr258,fr23,fr24,fr2,fr3,fr5,fr86,fr148,fr208,fr209,fr177,fr212,fr187,fr241,fr129,fr174,fr120],[4,1953364,1218968,164906068,1217084,8215184,115106360,48613348,115866416,(-1778512),994232,9170645,499748,103551644,(-48616352),43615868,26314868]⟩,⟨[fr258,fr23,fr24,fr2,fr3,fr38,fr148,fr199,fr208,fr209,fr177,fr39,fr200,fr48,fr222,fr158,fr241],[10,4883410,3047420,107166050,3042710,32893585,(-12493700),13461604,75458316,(-4446280),2485580,12355625,1249370,191212420,91706450,35109172,29273974]⟩,⟨[fr258,fr23,fr24,fr2,fr3,fr38,fr182,fr148,fr208,fr209,fr177,fr39,fr48,fr222,fr158,fr248,fr249],[6,2930046,1828452,48815232,1825626,19736151,19122818,57368454,66205216,(-2667768),1491348,7413375,99735012,25038990,36454892,1499244,39472302]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr3,fr38,fr86,fr182,fr148,fr208,fr209,fr177,fr212,fr39,fr205,fr206],[12,5860092,3656904,120328892,162576,3651252,39472302,199470024,116235524,314739288,220455640,(-5335536),2982696,42504375,14826750,48959724,2998488]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr148,fr250,fr251,fr177,fr252],[60,29300460,18284520,173320740,328037604,136964908,191129756,232428912,250685172,14992440,123227760,131574340,(-322704096),(-356919832),8892560,14913480,62745111]⟩,⟨[fr258,fr25,fr2,fr17,fr79,fr4,fr5,fr6,fr33,fr182,fr183,fr250,fr251,fr177,fr253,fr12,fr97],[36,147379028,260285268,59320380,70274136,8995464,73936656,153645444,130159752,43386584,46788444,(-453320),5335536,8948088,(-2421417),17580276,10970712]⟩,⟨[fr258,fr23,fr24,fr25,fr15,fr3,fr28,fr38,fr33,fr86,fr182,fr148,fr183,fr250,fr251,fr177,fr254],[12,5860092,3656904,53525236,32452896,3651252,2998488,24645552,9884500,9323908,25186508,68673512,53178628,94298664,1778512,2982696,18516471]⟩,⟨[fr258,fr23,fr24,fr25,fr2,fr17,fr79,fr4,fr5,fr6,fr33,fr182,fr148,fr183,fr255,fr256,fr177],[14,6836774,4266388,56955338,99069678,24952361,29212155,3498236,28753144,66208118,52770052,16513832,(-3228556),15774089,1048628,6224792,3479812]⟩]
private theorem frk13:FQ.allOk 16 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr74,fr1,fr35,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr96,fr12,fr97,fr98,fr99,fr100],[60,23114760,824214600,327738444,136562488,191232896,110536320,127872300,14995680,123123540,131910940,339808932,122682552,29198340,20035440,80785959,14398020,80785959]⟩,⟨[fr74,fr1,fr35,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr96,fr103,fr104,fr13,fr105,fr100],[60,23114760,824214600,327738444,136562488,191232896,110536320,127872300,14995680,123123540,131910940,339808932,122682552,80785959,29198340,20035440,14398020,80785959]⟩,⟨[fr74,fr1,fr35,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr96,fr107,fr104,fr108,fr109,fr100],[60,23114760,824214600,327738444,136562488,191232896,110536320,127872300,14995680,123123540,131910940,339808932,122682552,80785959,29198340,20035440,14398020,80785959]⟩,⟨[fr74,fr35,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr75,fr96,fr97,fr131,fr132,fr133,fr134,fr100],[60,824214600,327738444,136562488,191232896,110536320,127872300,14995680,123123540,131910940,23114760,122682552,11641881,29198340,8393559,362923692,14398020,80785959]⟩,⟨[fr258,fr1,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr96,fr12,fr97,fr98,fr99,fr100],[30,13338840,86660370,164018802,68482454,95564878,53469345,62597475,7496220,61613880,65787170,169567356,62745111,14650230,9142260,40338012,7456740,40338012]⟩,⟨[fr258,fr1,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr96,fr103,fr104,fr13,fr105,fr100],[30,13338840,86660370,164018802,68482454,95564878,53469345,62597475,7496220,61613880,65787170,169567356,62745111,40338012,14650230,9142260,7456740,40338012]⟩,⟨[fr258,fr1,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr76,fr96,fr107,fr104,fr108,fr109,fr100],[30,13338840,86660370,164018802,68482454,95564878,53469345,62597475,7496220,61613880,65787170,169567356,62745111,40338012,14650230,9142260,7456740,40338012]⟩,⟨[fr258,fr25,fr2,fr15,fr27,fr17,fr79,fr4,fr5,fr33,fr75,fr96,fr97,fr131,fr132,fr133,fr134,fr100],[30,86660370,164018802,68482454,95564878,53469345,62597475,7496220,61613880,65787170,13338840,62745111,5824698,14650230,3317562,182906196,7456740,40338012]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointG128_2_63:Rules53 .g 128 ⟨17990050,17701117,-16626131,4262410,9475149,-13736960,-2879602,0,385246,50,249928,2052059,-5107979,0,486639,333924,239967⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 0 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor ez ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi av ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases step53 k (35) with d2x0|d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit re ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.he.1 h.q.hv.2 z0x0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (34) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut rb ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut rb ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor un av uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 13 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 15 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 16 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (115) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 4 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d0x0 d1x0
     ·rcases step53 r (114) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 a (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax0 wax1 d1x0 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 6 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (57) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d2x1 d2x2
     ·rcases step53 r (116) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 1 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hc h.q.hX h.q.ha ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (84) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (181) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 h.q.ha lm high.eq g0x0 d0x0 d1x1 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hL h.q.hX h.q.he.2 ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3 d2x0 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.hL h.q.hX h.q.he.2 h.bi ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3 d2x0 d3x0 d5x0
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hL h.q.hX h.q.he.2 h.bi ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi ut high.eq g0x0 g0x1 y d1x0 d1x2 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (181) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 8 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d3x0
      ·rcases step53 p (192) with d4x0|d4x0
       ·rcases step53 w (341) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.he.2 high.eq g0x0 d0x0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (85) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 lm high.eq g0x0 d1x1 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut high.eq high.w5 g0x0 g0x1 y d1x0 d1x3 d2x0 d3x0 d6x0
       ·rcases step53 r (170) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d1x1 d5x0
        ·rcases step53 w (341) with d6x0|d6x0
         ·rcases step53 p (194) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.he.2 high.eq g0x0 d0x0 d1x2 d1x3 d2x0 d3x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut g0x0 g0x1 y d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d3x0 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 11 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem pointG128_4_63:Rules53 .g 128 ⟨18001552,17697281,-16622502,4173165,9561409,-13733973,-2982692,0,444628,16622652,249874,2053796,-5104558,0,488341,304742,248558⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 5 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.pay.floor ez ezr erz z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi av ezr erz z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d1x2 d1x3
    ·rcases step53 k (35) with d2x0|d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 26 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit re ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 27 ζ h.q.hc h.q.hL h.q.hX h.bi h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 1 h.q.he.1 h.q.hv.2 z0x0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (34) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut rb ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi um ut rb ez ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 13 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.pos h.pay.pole.1 h.pay.floor un av uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk9 31 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hL h.q.hX h.q.hi h.b0 h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 16 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 17 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 18 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 19 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 20 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 21 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ut ur cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 22 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (57) with d0x0|d0x0
    ·rcases step53 k (69) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 9 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·rcases step53 i (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 3 h.q.he.2 h.q.hv.1 h.q.ha h.b0 hg la high.eq wax0 d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.ha h.bi h.pay.pos ut av hg ie high.eq wax0 wax1 d1x0 d2x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 w (141) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 25 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 3 h.q.hv.1 h.b0 h.so ie wax0 d0x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos um hg high.eq wax0 wax1 wax2 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 0 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 1 ζ h.q.hc h.q.hX h.bi ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 4 ζ h.q.hc h.q.hX h.q.hi h.bi ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi ut uv ie high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 12 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 4 h.q.hv.1 h.q.hv.2 h.q.ha ie lm g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 13 ζ h.q.hL h.q.hX h.q.hv.2 h.bi h.pay.floor av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 14 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.pay.floor ie lm high.eq g0x0 g0x1 y d0x0 d1x1 d2x0 d3x0 d4x0
       ·rcases splitGap53 h.modT (by decide) (4) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 15 ζ h.q.hL h.q.hX h.q.he.1 h.bi um ie lm high.eq g0x0 g0x1 y d0x0 d1x1 d3x0 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 16 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.pay.floor um ie lm high.eq g0x0 g0x1 y d0x0 d3x0 d4x2 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x4
    ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
     ·rcases step53 r (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 4 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d1x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (194) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 17 ζ h.q.hL h.q.hX h.bi ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 18 ζ h.q.hL h.q.hX h.q.ha h.bi ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 5 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 19 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 20 ζ h.q.hL h.q.hX h.q.hi h.bi h.pay.pole.1 ie high.eq g0x0 g0x1 y d0x0 d1x3 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (181) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk6 8 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 h.q.hi d1x1 d2x0 d4x0
       ·rcases step53 p (192) with d5x0|d5x0
        ·rcases step53 w (341) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 1 h.q.he.2 high.eq g0x0 d0x0 d1x2 d1x3 d2x0 d3x0 d5x0 d6x0
         ·rcases splitGap53 h.q.hp (by decide) (85) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 1 h.q.he.2 lm high.eq g0x0 d1x1 d2x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 21 ζ h.q.hL h.q.hX h.q.hi h.bi ut high.eq high.w5 g0x0 g0x1 y d1x0 d1x3 d2x0 d3x0 d4x0 d7x0
        ·rcases step53 r (170) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d1x1 d6x0
         ·rcases step53 w (341) with d7x0|d7x0
          ·rcases step53 p (194) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk7 2 h.q.he.2 high.eq g0x0 d0x0 d1x2 d1x3 d2x0 d3x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hL h.q.hX h.q.hi h.bi ut g0x0 g0x1 y d1x0 d2x0 d3x0 d4x0 d6x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 22 ζ h.q.hL h.q.hX h.q.hi h.bi ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d3x0 d4x0 d5x0 d7x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 23 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 23 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 24 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 25 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk13 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
