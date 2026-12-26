import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18672444 (.sub (.v 0) (.v 1))) (.mul 17473531 (.v 1))) (.mul (-16410827) (.v 2))) (.mul 4325788 (.v 3))) (.mul 9234599 (.sub (.v 4) (.v 5)))) (.mul (-13559788) (.v 6))) (.mul (-3637656) (.sub (.v 7) (.v 5)))) (.mul 814894 (.v 8))) (.mul 246707 (.v 9))) (.mul 2155140 (.v 10))) (.mul 1057194 (.v 11))) (.mul 161487 (.v 12))) (.mul 243097 (.v 13))) (.mul 491496 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr19:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr20:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr21:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr22:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr23:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr26:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fr27:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr29:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr30:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr31:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr32:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr33:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr34:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fr35:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr36:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr37:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr38:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr39:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr41:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr42:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr44:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr47:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr48:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr51:FQ.R:=.le (.v 9) (.k 539)
private noncomputable def fr52:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr54:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr55:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr56:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr57:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr58:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr60:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr62:FQ.R:=.le (.add (.k 539) (.k 1)) (.v 9)
private noncomputable def fr63:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr64:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr65:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr67:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fr68:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr69:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr70:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr71:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr72:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fr73:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def fr74:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr75:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr76:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul (-2) (.k 128))
private noncomputable def fr77:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def fr78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 128 (.neg (.k 3)))
private noncomputable def fr81:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr82:FQ.R:=.le (.mul 128 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr83:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr84:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr85:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr86:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fr88:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr89:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr90:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr92:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18672444 (.sub (.v 0) (.v 1))) (.mul 17473531 (.v 1))) (.mul (-16410827) (.v 2))) (.mul 4325788 (.v 3))) (.mul 9234599 (.sub (.v 4) (.v 5)))) (.mul (-13559788) (.v 6))) (.mul (-3637656) (.sub (.v 7) (.v 5)))) (.mul 814894 (.v 8))) (.mul 50 (.v 6))) (.mul 246707 (.v 9))) (.mul 2155140 (.v 10))) (.mul (-4324166) (.v 15))) (.mul 1057194 (.v 11))) (.mul 161487 (.v 12))) (.mul 243097 (.v 13))) (.mul 491496 (.v 14))) (.k 0)
private noncomputable def fr93:FQ.R:=.le (.sub (.v 15) (.k 128)) (.v 8)
private noncomputable def fr94:FQ.R:=.le (.k 128) (.v 15)
private noncomputable def fr95:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr96:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18672444 (.sub (.v 0) (.v 1))) (.mul 17473531 (.v 1))) (.mul (-16410827) (.v 2))) (.mul 4325788 (.v 3))) (.mul 9234599 (.sub (.v 4) (.v 5)))) (.mul (-13559788) (.v 6))) (.mul (-3637656) (.sub (.v 7) (.v 5)))) (.mul 814894 (.v 8))) (.mul 50 (.v 6))) (.mul 246707 (.v 9))) (.mul 2155140 (.v 10))) (.mul (-4324166) (.v 16))) (.mul 1057194 (.v 11))) (.mul 161487 (.v 12))) (.mul 243097 (.v 13))) (.mul 491496 (.v 14))) (.k 0)
private noncomputable def fr97:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 8)
private noncomputable def fr98:FQ.R:=.le (.k 128) (.v 16)
private noncomputable def fr99:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr100:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr102:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr103:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr104:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr105:FQ.R:=.eq (.v 15) (.k 128)
private noncomputable def fr106:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fr107:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fr108:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr109:FQ.R:=.eq (.v 16) (.mul 2 (.k 128))
private noncomputable def fr110:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr111:FQ.R:=.eq (.v 16) (.mul 3 (.k 128))
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr113:FQ.R:=.le (.mul 4 (.k 128)) (.v 16)
private noncomputable def fr114:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr115:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr116:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 128))
private noncomputable def fr117:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr118:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr119:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr120:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def fr121:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr122:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fr123:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr125:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr126:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr127:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr128:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr129:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr130:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fr131:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr132:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def fr133:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr134:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.k 128)) (.v 12)
private noncomputable def fr136:FQ.R:=.le (.mul 1 (.k 128)) (.v 14)
private noncomputable def fr137:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def fr138:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def fr139:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr140:FQ.R:=.le (.mul 6 (.k 128)) (.v 14)
private noncomputable def fr141:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def fr142:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr143:FQ.R:=.le (.mul 4 (.k 128)) (.v 12)
private noncomputable def fr144:FQ.R:=.le (.mul 3 (.k 128)) (.v 13)
private noncomputable def fr145:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def fr146:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr149:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr150:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr151:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr154:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def fr155:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.k 128)) (.v 16)
private noncomputable def fr157:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr159:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def fr160:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr161:FQ.R:=.le (.mul 2 (.k 128)) (.v 15)
private noncomputable def fr162:FQ.R:=.le (.add (.mul (-2) (.k 128)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr163:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr164:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr165:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr166:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))
private noncomputable def fr169:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 128))
private noncomputable def fr170:FQ.R:=.le (.v 4) (.k 127)
private noncomputable def fr171:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 0)
private noncomputable def fr172:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 63))
private noncomputable def fr173:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr174:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 128))
private noncomputable def fr176:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr177:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr178:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr179:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr182:FQ.R:=.le (.v 4) (.k 102)
private noncomputable def fr183:FQ.R:=.le (.add (.k 102) (.k 1)) (.v 4)
private noncomputable def fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr185:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr186:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr187:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr188:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr189:FQ.R:=.eq (.v 16) (.k 128)
private noncomputable def fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr191:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr192:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr193:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr195:FQ.R:=.le (.v 9) (.k 1013)
private noncomputable def fr196:FQ.R:=.le (.add (.k 1013) (.k 1)) (.v 9)
private noncomputable def fr197:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr198:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr199:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr200:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr201:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr202:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr203:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def fr204:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def fr205:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr206:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr207:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr208:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr210:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr211:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr212:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr213:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr215:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr216:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr217:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 128))
private noncomputable def fr218:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 128))
private noncomputable def fr219:FQ.R:=.le (.mul 11 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr220:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 128))
private noncomputable def fr221:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr222:FQ.R:=.eq (.v 5) (.mul 3 (.k 128))
private noncomputable def fr223:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 127))
private noncomputable def fr224:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr225:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr226:FQ.R:=.eq (.v 15) (.mul 3 (.k 128))
private noncomputable def fr227:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr228:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 128))
private noncomputable def fr229:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr230:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr231:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr232:FQ.R:=.le (.v 4) (.k 256)
private noncomputable def fr233:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 4)
private noncomputable def fr234:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr235:FQ.R:=.eq (.v 8) (.mul 3 (.k 128))
private noncomputable def fr236:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 128))
private noncomputable def fr237:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr238:FQ.R:=.le (.v 7) (.k 1)
private noncomputable def fr239:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr240:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fr241:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fr242:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr243:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr244:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr245:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr246:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr247:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr248:FQ.R:=.eq (.v 7) (.mul 3 (.k 128))
private noncomputable def fr249:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 16 (.k 128))
private noncomputable def fr250:FQ.R:=.le (.k 2) (.v 6)
private noncomputable def fr251:FQ.R:=.eq (.v 6) (.mul 3 (.k 128))
private noncomputable def fr252:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 128))
private noncomputable def fr253:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr254:FQ.R:=.le (.mul 17 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr255:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18574273 (.sub (.v 0) (.v 1))) (.mul 17506272 (.v 1))) (.mul (-16441801) (.v 2))) (.mul 4249050 (.v 3))) (.mul 9336826 (.sub (.v 4) (.v 5)))) (.mul (-13585276) (.v 6))) (.mul (-3914811) (.sub (.v 7) (.v 5)))) (.mul 1093076 (.v 8))) (.mul 247170 (.v 9))) (.mul 1981016 (.v 10))) (.mul 610238 (.v 11))) (.mul 119114 (.v 12))) (.mul 291223 (.v 13))) (.mul 467793 (.v 14))) (.k 0)
private noncomputable def fr256:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr257:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18574273 (.sub (.v 0) (.v 1))) (.mul 17506272 (.v 1))) (.mul (-16441801) (.v 2))) (.mul 4249050 (.v 3))) (.mul 9336826 (.sub (.v 4) (.v 5)))) (.mul (-13585276) (.v 6))) (.mul (-3914811) (.sub (.v 7) (.v 5)))) (.mul 1093076 (.v 8))) (.mul 16760541 (.v 6))) (.mul 247170 (.v 9))) (.mul 1981016 (.v 10))) (.mul (-4156834) (.v 15))) (.mul 610238 (.v 11))) (.mul 119114 (.v 12))) (.mul 291223 (.v 13))) (.mul 467793 (.v 14))) (.k 0)
private noncomputable def fr258:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18574273 (.sub (.v 0) (.v 1))) (.mul 17506272 (.v 1))) (.mul (-16441801) (.v 2))) (.mul 4249050 (.v 3))) (.mul 9336826 (.sub (.v 4) (.v 5)))) (.mul (-13585276) (.v 6))) (.mul (-3914811) (.sub (.v 7) (.v 5)))) (.mul 1093076 (.v 8))) (.mul 16760541 (.v 6))) (.mul 247170 (.v 9))) (.mul 1981016 (.v 10))) (.mul (-4156834) (.v 16))) (.mul 610238 (.v 11))) (.mul 119114 (.v 12))) (.mul 291223 (.v 13))) (.mul 467793 (.v 14))) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr260:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr261:FQ.R:=.le (.k 128) (.v 8)
private noncomputable def fr262:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 4 (.k 128))
private noncomputable def fr263:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 50))
private noncomputable def fr264:FQ.R:=.le (.mul 2 (.add (.k 50) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr265:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 51))
private noncomputable def fr266:FQ.R:=.le (.mul 2 (.add (.k 51) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr267:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr268:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr269:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 128))
private noncomputable def fr271:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fr272:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr273:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr274:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fr275:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr276:FQ.R:=.le (.v 9) (.k 1039)
private noncomputable def fr277:FQ.R:=.le (.add (.k 1039) (.k 1)) (.v 9)
private noncomputable def fr278:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def fr279:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def fr280:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr281:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr282:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr283:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr147,fr151],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr121,fr122,fr123],[1,1,1]⟩,⟨[fr121,fr151,fr152],[1,1,1]⟩,⟨[fr121,fr171,fr172],[1,1,1]⟩,⟨[fr121,fr203,fr204],[1,1,1]⟩,⟨[fr147,fr224,fr225],[2,1,1]⟩,⟨[fr247,fr151,fr152],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr115,fr116,fr117,fr118,fr119,fr120],[12,1,6,(-6),2,10]⟩,⟨[fr18,fr20,fr145,fr146,fr147,fr148],[4,1,1,1,3,2]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr20,fr74,fr75,fr76,fr77],[4,4,4,1,4]⟩,⟨[fr197,fr28,fr198,fr199,fr200,fr201,fr202],[7,6,8,2,3,3,12]⟩,⟨[fr197,fr2,fr208,fr209,fr210,fr211],[2,1,1,1,(-3),1]⟩,⟨[fr197,fr20,fr221,fr28,fr199,fr222,fr223],[5,3,3,3,1,(-4),6]⟩,⟨[fr197,fr28,fr198,fr199,fr200,fr201,fr278],[19,6,8,2,3,3,12]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr18,fr19,fr20,fr21,fr173,fr174,fr175,fr176],[14,4,2,2,2,6,1,2]⟩,⟨[fr20,fr242,fr243,fr244,fr64,fr245],[3,3,1,2,1,2]⟩,⟨[fr197,fr221,fr244,fr208,fr251,fr210,fr211,fr252],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr18,fr20,fr21,fr173,fr270,fr268,fr271,fr59],[28,4,4,12,(-1),4,12,12]⟩,⟨[fr2,fr244,fr279,fr200,fr209,fr201,fr280,fr64],[8,3,6,1,3,4,9,6]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr7,fr18,fr19,fr20,fr21,fr22,fr23,fr24,fr25],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr18,fr19,fr40,fr20,fr163,fr164,fr165,fr166,fr167],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr18,fr19,fr40,fr20,fr163,fr164,fr165,fr166,fr168],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr18,fr19,fr40,fr20,fr163,fr164,fr166,fr169,fr170],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr18,fr19,fr20,fr163,fr164,fr165,fr166,fr169,fr177],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr18,fr20,fr163,fr166,fr248,fr249,fr250,fr240,fr147],[32,8,8,(-4),(-8),(-1),4,20,24]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr18,fr20,fr21,fr234,fr235,fr236,fr237,fr238,fr239,fr240],[40,16,16,28,56,(-11),72,28,24,76]⟩,⟨[fr64,fr18,fr19,fr53,fr20,fr21,fr261,fr234,fr262,fr263],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr18,fr53,fr20,fr21,fr261,fr173,fr234,fr262,fr182,fr264],[14,6,2,2,12,6,(-6),1,16,6]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,1629788,8310227,2397826,2114388,493414,4310280,485137,1198,10708749,483939,15926888,(-8651576),322974,486194,982992]⟩,⟨[fr0,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[2,1629788,8310227,2397826,493414,4310280,485137,1198,10708749,483939,15926888,(-8651576),322974,486194,2114388,982992]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr3,fr64,fr41,fr65,fr31,fr10,fr11,fr32,fr33,fr16,fr17],[3,2444682,484461,729291,7614503,3596739,14685591,544452,246707,24511744,1988409,14179211,24513541,(-5711411),3171582,1474488]⟩,⟨[fr0,fr1,fr26,fr44,fr2,fr20,fr68,fr4,fr5,fr41,fr69,fr31,fr70,fr71,fr72,fr73],[12,9778728,1937844,72616028,124738988,12320168,26707124,12686328,2960484,25861680,15439956,90101428,93870440,27703797,2917164,5897952]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr5,fr41,fr69,fr31,fr70,fr71,fr16,fr17],[12,9778728,1937844,2917164,72616028,124738988,12320168,26707124,2960484,25861680,15439956,90101428,93870440,27703797,12686328,5897952]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr78,fr3,fr4,fr5,fr6,fr69,fr70,fr79,fr52,fr80],[4,3259576,645948,972388,54239152,15652576,9466004,4795652,4228776,986828,8620560,22387772,22387772,1965984,65643308,7268615]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr79,fr81,fr52,fr82,fr59,fr83],[3,2444682,484461,729291,15925091,32127000,4366705,7963444,3171582,740121,1474488,24754273,17378705,737107,16790829,6465420]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr5,fr6,fr70,fr79,fr81,fr52,fr82,fr59,fr86],[4,3259576,645948,972388,69891728,4795652,4228776,986828,8620560,2396,1965984,54239152,65643308,6291173,22387772,31853776]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr18,fr20,fr68,fr4,fr5,fr6,fr31,fr87,fr79,fr59,fr88],[4,3259576,645948,972388,47566606,49512334,22325122,27120774,4228776,986828,8620560,6672546,7268615,1965984,22387772,49508546]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr5,fr69,fr87,fr79,fr81,fr52,fr90,fr83],[1,814894,161487,243097,7962845,9510087,1198913,1057194,246707,7963444,417918,491496,5596943,16410827,2366501,2155140]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr5,fr6,fr91,fr87,fr79,fr81,fr57,fr59,fr60],[1,814894,161487,243097,9510087,1198913,1057194,246707,2155140,7963444,417918,491496,5596943,483939,5596943,7962845]⟩,⟨[fr255,fr1,fr2,fr3,fr68,fr4,fr5,fr6,fr7,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,2186152,7955471,2135402,600,1220476,494340,3962032,115279,10729951,114679,16325922,(-8496900),238228,582446,935586]⟩,⟨[fr255,fr1,fr2,fr3,fr68,fr5,fr6,fr7,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[2,2186152,7955471,2135402,600,494340,3962032,115279,10729951,114679,16325922,(-8496900),238228,582446,1220476,935586]⟩,⟨[fr255,fr1,fr26,fr27,fr18,fr3,fr64,fr41,fr65,fr31,fr10,fr11,fr32,fr33,fr16,fr17],[2,2186152,238228,582446,4714624,2136002,10892306,7312,164780,16742878,957230,9470444,16744078,(-3772325),1220476,935586]⟩,⟨[fr255,fr1,fr26,fr27,fr18,fr3,fr4,fr64,fr41,fr65,fr31,fr10,fr11,fr32,fr66,fr67],[2,2186152,238228,582446,4714624,2136002,1220476,10892306,7312,164780,16742878,957230,9470444,16744078,3772325,935586]⟩,⟨[fr255,fr1,fr26,fr44,fr2,fr20,fr68,fr4,fr5,fr41,fr69,fr31,fr70,fr71,fr72,fr73],[2,2186152,238228,12163958,20514136,2333250,4469252,1220476,494340,3962032,2919966,15006594,15313282,4668413,582446,935586]⟩,⟨[fr255,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr5,fr41,fr69,fr31,fr70,fr71,fr16,fr17],[2,2186152,238228,582446,12163958,20514136,2333250,4469252,494340,3962032,2919966,15006594,15313282,4668413,1220476,935586]⟩,⟨[fr255,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr41,fr69,fr31,fr70,fr87,fr79],[2,2186152,238228,582446,12163958,20514136,2333250,4469252,1220476,494340,3962032,2919966,15006594,15313282,3732827,935586]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr26,fr27,fr18,fr28,fr3,fr4,fr29,fr30,fr31,fr10,fr11,fr32,fr33,fr34,fr35],[1,814894,161487,243097,6849398,1583054,1198913,1057194,126977,725627,3133724,1111381,8589056,8081912,(-2532701),491496,119730]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr28,fr3,fr4,fr30,fr31,fr10,fr11,fr32,fr33,fr34,fr36,fr35],[3,2444682,484461,729291,18516562,939852,3596739,3171582,3700605,12448620,1048557,24751352,28309000,(-8106011),1474488,126977,359190]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr37,fr6,fr7,fr38,fr31,fr10,fr33,fr34,fr36,fr39],[3,2444682,484461,729291,24540905,3596739,3171582,34992147,6465420,2385442,397033,30056210,9389619,(-15384599),1474488,246707,38692752]⟩,⟨[fr0,fr1,fr26,fr27,fr40,fr2,fr18,fr28,fr3,fr4,fr37,fr41,fr11,fr33,fr34,fr42,fr43],[2,1629788,322974,486194,4843267,1257270,23702822,1325606,2397826,2114388,2467070,5596943,30729308,(-4629964),982992,1286663,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr18,fr3,fr4,fr37,fr6,fr7,fr10,fr11,fr33,fr34,fr45],[2,1629788,322974,486194,3699407,6191410,11551614,2397826,2114388,7401210,4310280,11193886,11193886,10992748,(-4629964),982992,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr46,fr3,fr4,fr47,fr41,fr9,fr11,fr33,fr34,fr42,fr48,fr49],[2,1629788,322974,486194,13839334,2396,2397826,2114388,1300673,4969506,1254874,23330494,(-4629964),982992,659226,3699407,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr3,fr4,fr37,fr41,fr31,fr33,fr34,fr42,fr50,fr51,fr52,fr53,fr54],[174,141791556,28098738,42298878,208610862,183951756,3120003709,486934041,2116871857,(-673234288),85520304,111939681,48506251,54085484,738612041,1524735804,760496371]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr37,fr41,fr11,fr33,fr34,fr42,fr50,fr52,fr55],[2,1629788,322974,486194,24761573,594467,2397826,2114388,22866433,5596943,1124468,(-4629964),982992,1286663,246707,30572718,3129873]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr3,fr4,fr37,fr6,fr41,fr9,fr31,fr33,fr34,fr50,fr52,fr56],[2,1629788,322974,486194,15966421,2397826,2114388,19736560,2405444,1904836,7384214,2535406,(-4629964),982992,246707,30286248,1124468]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr6,fr33,fr34,fr50,fr51,fr57,fr58,fr59,fr60,fr61],[15,12223410,2422305,3646455,178486803,17983695,15857910,32327100,(-36130315),7372440,1990861,281117,246162405,159268880,83954145,193442515,362674685]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr18,fr3,fr4,fr37,fr6,fr7,fr10,fr11,fr33,fr34,fr50,fr62],[75,61117050,12111525,18232275,713219387,803150185,89918475,79289550,47920,161635500,419746765,419758745,597222360,(-81114515),36862200,599,18501827]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr37,fr6,fr7,fr31,fr10,fr11,fr33,fr34,fr63],[2,1629788,322974,486194,5382741,9442216,2397826,2114388,17269490,4310280,1325606,8184946,6259746,6058608,(-4629964),982992,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr28,fr3,fr4,fr29,fr30,fr31,fr10,fr11,fr32,fr66,fr67,fr35],[1,814894,161487,243097,6849398,1583054,1198913,1057194,126977,725627,3133724,1111381,8589056,8081912,2532701,491496,119730]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr37,fr41,fr38,fr65,fr31,fr10,fr66,fr67,fr42,fr39],[6,4889364,968922,1458582,28358422,7193478,6343164,77385504,9209787,13129416,493414,77381910,3976818,30769198,2948976,8120883,77385504]⟩,⟨[fr0,fr1,fr26,fr27,fr40,fr2,fr18,fr28,fr3,fr4,fr37,fr41,fr11,fr66,fr67,fr42,fr43],[2,1629788,322974,486194,4843267,1257270,23702822,1325606,2397826,2114388,2467070,5596943,30729308,4629964,982992,1286663,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr18,fr3,fr4,fr37,fr6,fr7,fr10,fr11,fr66,fr67,fr45],[2,1629788,322974,486194,3699407,6191410,11551614,2397826,2114388,7401210,4310280,11193886,11193886,10992748,4629964,982992,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr46,fr3,fr4,fr47,fr41,fr9,fr11,fr66,fr67,fr42,fr48,fr49],[2,1629788,322974,486194,13839334,2396,2397826,2114388,1300673,4969506,1254874,23330494,4629964,982992,659226,3699407,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr37,fr6,fr7,fr31,fr10,fr11,fr66,fr67,fr50],[2,1629788,322974,486194,448601,21777566,2397826,2114388,19736560,4310280,1325606,18053226,6259746,1124468,4629964,982992,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr37,fr6,fr7,fr31,fr10,fr11,fr66,fr67,fr63],[2,1629788,322974,486194,5382741,9442216,2397826,2114388,17269490,4310280,1325606,8184946,6259746,6058608,4629964,982992,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr6,fr29,fr87,fr79,fr52,fr59,fr89,fr48],[12,9778728,1937844,2917164,159756972,4167672,28321928,42708884,12686328,25861680,2960484,47793653,5897952,26094388,67163316,204941980,103951232]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr6,fr87,fr79,fr52,fr59,fr89,fr48,fr45],[12,9778728,1937844,2917164,155316246,51535416,22400960,36787916,12686328,25861680,47793653,5897952,49778260,67163316,252309724,103951232,1480242]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr6,fr87,fr79,fr52,fr59,fr89,fr48,fr50],[2,1629788,322974,486194,25886041,6122166,4555850,6953676,2114388,4310280,9404733,982992,5006950,11193886,46163404,13213422,246707]⟩,⟨[fr0,fr1,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr6,fr87,fr79,fr52,fr59,fr89,fr48,fr63],[12,9778728,1937844,2917164,155316246,21930576,32269240,46656196,12686328,25861680,57661933,5897952,10305140,67163316,272046284,84214672,1480242]⟩,⟨[fr92,fr26,fr27,fr44,fr2,fr78,fr20,fr68,fr4,fr5,fr6,fr7,fr38,fr93,fr94,fr79,fr95],[1,161487,243097,13559738,3440385,2948428,472759,1671672,1057194,246707,2155140,4127196,9724139,814894,11027958,491496,7268615]⟩,⟨[fr92,fr26,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr38,fr93,fr94,fr101,fr67,fr95],[3,484461,729291,40679214,7372727,4366705,7963444,3171582,740121,6465420,587876,17378705,2444682,38980730,737381,1474488,24754273]⟩,⟨[fr92,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr38,fr93,fr94,fr102,fr13,fr67,fr95],[3,729291,40679214,7372727,4366705,7963444,3171582,740121,6465420,587876,17378705,2444682,38980730,737381,484461,1474488,24754273]⟩,⟨[fr92,fr1,fr27,fr2,fr20,fr4,fr5,fr6,fr103,fr104,fr102,fr13,fr67,fr52,fr105,fr59,fr106],[4,3259576,972388,10987416,11129938,4228776,986828,8620560,15925590,38313362,(-4325139),645948,1965984,1940948,17296664,22387772,31848584]⟩,⟨[fr92,fr1,fr27,fr44,fr2,fr3,fr4,fr5,fr6,fr104,fr102,fr13,fr67,fr52,fr105,fr59,fr107],[1,814894,243097,7962795,17473531,1198913,1057194,246707,2155140,5596943,909414,161487,491496,16410827,4324166,5596943,7963444]⟩,⟨[fr92,fr1,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr102,fr13,fr67,fr57,fr59,fr105,fr124],[3,2444682,729291,15924941,32127000,4366705,7963444,3171582,740121,6465420,737381,484461,1474488,17378705,16790829,12972498,24754273]⟩,⟨[fr92,fr1,fr2,fr3,fr4,fr5,fr47,fr41,fr69,fr9,fr142,fr105,fr143,fr144,fr140,fr52,fr86],[1,814894,16186868,1198913,1057194,246707,12273724,2155140,649,1286014,(-4325139),4324166,161487,243097,491496,16410827,7962795]⟩,⟨[fr92,fr1,fr44,fr2,fr3,fr4,fr5,fr6,fr142,fr105,fr143,fr144,fr140,fr52,fr88,fr59,fr149],[1,814894,13559738,17473531,1198913,1057194,246707,2155140,9234599,4324166,161487,243097,491496,16410827,5596943,5596943,13560387]⟩,⟨[fr92,fr1,fr44,fr20,fr68,fr4,fr5,fr6,fr47,fr128,fr105,fr143,fr144,fr140,fr52,fr59,fr150],[3,2444682,15924941,2891943,6488682,3171582,740121,6465420,24754273,1474762,12972498,484461,729291,1474488,17378705,16790829,32127000]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr92,fr1,fr44,fr2,fr3,fr4,fr5,fr69,fr8,fr142,fr105,fr143,fr144,fr140,fr52,fr90,fr83],[1,814894,13559738,3913144,1198913,1057194,246707,7963444,5596943,3637656,4324166,161487,243097,491496,16410827,13560387,2155140]⟩,⟨[fr92,fr1,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr128,fr105,fr143,fr144,fr140,fr57,fr59,fr153],[3,2444682,15924941,32127000,2891943,6488682,3171582,740121,6465420,1474762,12972498,484461,729291,1474488,17378705,16790829,24754273]⟩,⟨[fr92,fr1,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr105,fr181,fr13,fr72,fr73,fr183,fr59,fr52],[3,2444682,40679214,32127000,4366705,7963444,3171582,740121,6465420,12972498,737381,484461,729291,1474488,24754273,16790829,17378705]⟩,⟨[fr92,fr44,fr2,fr20,fr68,fr4,fr5,fr226,fr227,fr73,fr228,fr13,fr72,fr229,fr52,fr59,fr230],[3,15924941,32127000,4366705,7963444,3171582,740121,11342710,814894,1474488,737381,484461,729291,24754273,17378705,3859989,6465420]⟩,⟨[fr92,fr2,fr18,fr3,fr4,fr5,fr6,fr188,fr226,fr227,fr73,fr228,fr13,fr72,fr229,fr59,fr232],[3,28530261,46328847,3596739,3171582,740121,6465420,23890332,11342710,814894,1474488,(-3244341),484461,729291,40679214,16790829,47778717]⟩,⟨[fr92,fr44,fr2,fr3,fr4,fr5,fr6,fr226,fr227,fr73,fr228,fr13,fr72,fr229,fr52,fr59,fr241],[3,23888385,52420593,3596739,3171582,740121,6465420,11342710,814894,1474488,2728242,484461,729291,16790829,49232481,16790829,23890332]⟩,⟨[fr92,fr44,fr20,fr68,fr4,fr5,fr6,fr226,fr227,fr73,fr228,fr13,fr72,fr229,fr52,fr59,fr150],[3,15924941,4366705,7963444,3171582,740121,6465420,11342710,814894,1474488,737381,484461,729291,24754273,17378705,16790829,32127000]⟩,⟨[fr255,fr1,fr26,fr27,fr18,fr28,fr3,fr4,fr29,fr31,fr10,fr11,fr256,fr32,fr33,fr34,fr35],[18,19675368,2144052,5242014,111547816,33956967,19224018,10984284,2468044,56823454,38893055,136445335,12373124,134235403,(-43866973),8420274,1981016]⟩,⟨[fr255,fr1,fr26,fr27,fr18,fr28,fr3,fr4,fr31,fr10,fr11,fr256,fr32,fr33,fr34,fr36,fr35],[54,59026104,6432156,15726042,265538216,42637845,57672054,32952852,229703418,116679165,345166861,66735900,466875353,(-141473095),25260822,2468044,5943048]⟩,⟨[fr255,fr1,fr26,fr27,fr2,fr3,fr4,fr37,fr6,fr7,fr38,fr31,fr10,fr33,fr34,fr36,fr39],[4,4372304,476456,1164892,32782408,4272004,2440952,47485644,7924064,3187100,1272640,40892044,11801260,(-20651911),1871172,329560,52429044]⟩,⟨[fr255,fr1,fr26,fr27,fr40,fr2,fr18,fr28,fr3,fr4,fr37,fr41,fr11,fr33,fr34,fr42,fr43],[2,2186152,238228,582446,5223220,888582,24488842,957230,2136002,1220476,2471700,5422015,31157922,(-4596225),935586,1459983,247170]⟩,⟨[fr255,fr1,fr26,fr27,fr44,fr2,fr18,fr3,fr4,fr37,fr6,fr7,fr10,fr11,fr33,fr34,fr45],[2,2186152,238228,582446,3706350,5831982,11573102,2136002,1220476,7415100,3962032,10844030,10844030,11384322,(-4596225),935586,247170]⟩,⟨[fr255,fr1,fr26,fr27,fr18,fr46,fr3,fr4,fr47,fr41,fr9,fr11,fr33,fr34,fr42,fr48,fr49],[2,2186152,238228,582446,14606842,2400,2136002,1220476,1303298,4978924,886182,23745222,(-4596225),935586,1016892,3706350,247170]⟩,⟨[fr255,fr1,fr26,fr27,fr3,fr4,fr37,fr41,fr31,fr33,fr34,fr42,fr50,fr51,fr52,fr53,fr54],[174,190195224,20725836,50672802,185832174,106181412,3125860012,471715305,2120851924,(-670805875),81395982,127018521,48597220,54186860,740021450,1495321386,761917588]⟩,⟨[fr255,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr37,fr41,fr11,fr33,fr34,fr42,fr50,fr52,fr55],[2,2186152,238228,582446,24437180,409967,2136002,1220476,22723915,5422015,1497522,(-4596225),935586,1459983,247170,29888558,2950315]⟩,⟨[fr255,fr1,fr26,fr27,fr44,fr3,fr4,fr37,fr6,fr41,fr9,fr31,fr33,fr34,fr50,fr52,fr56],[2,2186152,238228,582446,15996202,2136002,1220476,19773600,2239093,1722939,7398152,2540348,(-4596225),935586,247170,30343254,1497522]⟩,⟨[fr255,fr1,fr26,fr27,fr2,fr3,fr4,fr6,fr33,fr34,fr50,fr51,fr57,fr58,fr59,fr60,fr61],[20,21861520,2382280,5824460,235831386,21360020,12204760,39620320,(-48458120),9355860,2721287,499174,328836020,217702960,108440300,258099085,489420480]⟩,⟨[fr255,fr1,fr26,fr27,fr2,fr18,fr3,fr4,fr37,fr6,fr7,fr10,fr11,fr33,fr34,fr50,fr62],[2,2186152,238228,582446,18683830,21457342,2136002,1220476,1280,3962032,10843390,10843710,16326762,(-2124685),935586,16,494308]⟩,⟨[fr255,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr37,fr6,fr7,fr31,fr10,fr11,fr33,fr34,fr63],[2,2186152,238228,582446,5392652,9089080,2136002,1220476,17301900,3962032,957230,8200498,5900630,6440922,(-4596225),935586,247170]⟩,⟨[fr257,fr26,fr27,fr2,fr19,fr20,fr68,fr4,fr5,fr6,fr41,fr69,fr93,fr94,fr212,fr79,fr95],[2,238228,582446,22424006,10183960,1951276,4087278,1220476,494340,572961,3389071,4065888,2186152,23735100,6350530,935586,14931308]⟩,⟨[fr257,fr26,fr27,fr2,fr20,fr68,fr4,fr5,fr41,fr38,fr93,fr94,fr212,fr259,fr104,fr101,fr67],[1,119114,291223,14507082,1653286,2721287,610238,247170,1981016,1459983,1093076,4158139,4096670,7221897,921405,298381,467793]⟩,⟨[fr257,fr27,fr2,fr19,fr20,fr68,fr4,fr5,fr41,fr38,fr93,fr94,fr212,fr102,fr13,fr67,fr95],[1,291223,6363780,921405,1653286,2721287,610238,247170,1981016,1459983,1093076,13222846,3175265,298381,119114,467793,8143302]⟩,⟨[fr257,fr1,fr40,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr8,fr128,fr158,fr105,fr143,fr144,fr140],[2,2186152,6350530,10090873,2113048,4249050,1220476,494340,3962032,10615872,10729951,1193524,5556653,8313668,238228,582446,935586]⟩,⟨[fr257,fr1,fr40,fr2,fr20,fr68,fr4,fr5,fr6,fr105,fr181,fr13,fr72,fr73,fr52,fr59,fr266],[1,1093076,11318567,10410412,1653286,2721287,610238,247170,1981016,4156834,298381,119114,291223,467793,5556653,5422015,8143302]⟩,⟨[fr257,fr1,fr26,fr18,fr20,fr68,fr4,fr5,fr6,fr105,fr184,fr14,fr17,fr268,fr59,fr271,fr272],[3,3279228,357342,24971689,15370270,18574273,1830714,741510,5943048,12470502,(-1707460),873669,1403379,34840318,16266045,31231236,9525795]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr26,fr27,fr2,fr20,fr68,fr4,fr5,fr6,fr84,fr79,fr81,fr52,fr82,fr59,fr39,fr85],[20,16297880,3229740,4861940,277880364,7877912,31856172,21143880,4934140,43102800,63700364,9829920,271195760,200791852,31455865,111938860,63700364,63700364]⟩,⟨[fr96,fr26,fr27,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr97,fr98,fr99,fr79,fr100],[30,4844610,7292910,406792140,172744362,80216564,92556208,93175596,129142986,31715820,7401210,64654200,55969430,24446820,191773116,17383203,14744880,148525638]⟩,⟨[fr96,fr26,fr27,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr97,fr98,fr101,fr67,fr100],[30,4844610,7292910,406792140,172744362,80216564,92556208,93175596,129142986,31715820,7401210,64654200,55969430,24446820,191773116,32128083,14744880,148525638]⟩,⟨[fr96,fr1,fr27,fr44,fr2,fr20,fr4,fr5,fr64,fr98,fr103,fr102,fr13,fr67,fr100,fr52,fr83,fr108],[2,1629788,486194,20969810,12746224,3751840,2114388,493414,11193886,8695220,6149666,911939,322974,982992,8671776,8222990,4310280,8671776]⟩,⟨[fr96,fr27,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr102,fr13,fr67,fr100,fr109,fr110],[30,7292910,406792140,172744362,80216564,92556208,93175596,129142986,31715820,7401210,64654200,55969430,32128083,4844610,14744880,148525638,(-191773116),(-24446820)]⟩,⟨[fr96,fr27,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr102,fr13,fr67,fr100,fr111,fr112],[30,7292910,406792140,172744362,80216564,92556208,93175596,129142986,31715820,7401210,64654200,55969430,32128083,4844610,14744880,148525638,(-183624176),8148940]⟩,⟨[fr96,fr27,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr102,fr13,fr67,fr100,fr113,fr114],[30,7292910,406792140,172744362,80216564,92556208,93175596,129142986,31715820,7401210,64654200,55969430,32128083,4844610,14744880,148525638,167326296,24446820]⟩,⟨[fr96,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr102,fr13,fr67,fr100,fr57,fr58,fr59,fr109,fr110],[10,2430970,135597380,57581454,31058532,43047662,10571940,2467070,21551400,10709361,1614870,4914960,49508546,(-8082378),(-49508546),55969430,(-63924372),(-8148940)]⟩,⟨[fr96,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr102,fr13,fr67,fr100,fr57,fr58,fr59,fr111,fr112],[30,7292910,406792140,172744362,93175596,129142986,31715820,7401210,64654200,32128083,4844610,14744880,148525638,(-24247134),(-148525638),167908290,(-183624176),8148940]⟩,⟨[fr96,fr27,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr102,fr13,fr67,fr100,fr57,fr58,fr59,fr113,fr114],[10,2430970,135597380,57581454,31058532,43047662,10571940,2467070,21551400,10709361,1614870,4914960,49508546,(-8082378),(-49508546),55969430,55775432,8148940]⟩,⟨[fr96,fr26,fr27,fr44,fr2,fr19,fr3,fr4,fr6,fr29,fr38,fr30,fr97,fr125,fr104,fr126,fr127,fr67],[1,161487,243097,12212188,21132912,11307298,1198913,1057194,2155140,246707,4856822,246707,814894,3509272,1100843,10923928,1574861,491496]⟩,⟨[fr92,fr1,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr38,fr94,fr128,fr13,fr72,fr132,fr130,fr133],[6,4889364,81358428,14745454,5783886,12977364,6343164,1480242,12930840,1175752,34757410,73072096,2949524,968922,1458582,24754273,2948976,24754273]⟩,⟨[fr92,fr1,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr38,fr94,fr128,fr137,fr135,fr14,fr136,fr133],[6,4889364,81358428,14745454,5783886,12977364,6343164,1480242,12930840,1175752,34757410,73072096,2949524,24754273,968922,1458582,2948976,24754273]⟩,⟨[fr92,fr1,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr38,fr94,fr128,fr141,fr135,fr139,fr140,fr133],[6,4889364,81358428,14745454,5783886,12977364,6343164,1480242,12930840,1175752,34757410,73072096,2949524,24754273,968922,1458582,2948976,24754273]⟩,⟨[fr92,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr41,fr9,fr93,fr142,fr158,fr159,fr160,fr161,fr162,fr133],[12,131758998,64248318,17466820,31853776,12686328,2960484,7758951,18102729,30957858,9778728,11798096,34757410,1937844,2917164,24492384,5897952,16650912]⟩,⟨[fr96,fr1,fr26,fr27,fr44,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr98,fr178,fr179,fr180,fr34],[10,8148940,1614870,2430970,92549718,14533792,14543262,74106194,10571940,2467070,3258011,18293389,6460884,55775432,43047662,(-49508546),10709361,4914960]⟩,⟨[fr96,fr1,fr44,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr98,fr178,fr179,fr181,fr13,fr72,fr73,fr182],[2,1629788,17783254,7268790,16274618,2114388,493414,2831671,1478609,2745556,15515224,9336222,(-12081778),2505217,322974,486194,982992,3633448]⟩,⟨[fr96,fr1,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr98,fr179,fr181,fr13,fr72,fr73,fr59,fr57,fr58],[10,8148940,135597380,57581454,31058532,43047662,10571940,2467070,21551400,55775432,(-49508546),10709361,1614870,2430970,4914960,55969430,(-8082378),(-49508546)]⟩,⟨[fr96,fr1,fr44,fr2,fr18,fr20,fr68,fr4,fr5,fr64,fr98,fr179,fr181,fr13,fr72,fr73,fr83,fr108],[10,8148940,135597380,57581454,8082378,31058532,43047662,10571940,2467070,55969430,55775432,(-49508546),10709361,1614870,2430970,4914960,21551400,49508546]⟩,⟨[fr96,fr1,fr26,fr44,fr18,fr20,fr68,fr4,fr5,fr6,fr7,fr30,fr98,fr179,fr184,fr14,fr17,fr185],[1,814894,161487,23156647,19194765,5025235,6224148,1057194,246707,2155140,26530057,10709000,17093834,(-10709000),2030627,243097,491496,9596909]⟩,⟨[fr96,fr1,fr26,fr44,fr2,fr20,fr68,fr4,fr5,fr6,fr7,fr30,fr98,fr179,fr184,fr14,fr17,fr186],[14,11408516,2260818,132245408,115168590,31963760,48748542,14800716,3453898,30171960,25915028,34757410,8976496,(-34757410),9234013,3403358,6880944,57590924]⟩,⟨[fr96,fr1,fr27,fr44,fr19,fr3,fr4,fr6,fr29,fr41,fr30,fr187,fr179,fr188,fr189,fr190,fr13,fr17],[6,4889364,1458582,63875906,9964538,7193478,6343164,3422355,1480242,9508485,4854896,16002280,44632186,20911382,51200248,(-9449166),968922,2948976]⟩,⟨[fr96,fr1,fr26,fr27,fr44,fr19,fr3,fr4,fr29,fr38,fr30,fr187,fr179,fr188,fr189,fr191,fr67,fr35],[9,7334046,1453383,2187873,73128374,28652542,10790217,9514746,1142793,18657780,6979669,42378625,126686849,23351863,122776692,22794309,4423464,1077570]⟩,⟨[fr96,fr1,fr26,fr27,fr18,fr19,fr3,fr4,fr41,fr179,fr189,fr191,fr67,fr42,fr192,fr193,fr194,fr195],[6,4889364,968922,1458582,557123298,563033350,7193478,6343164,16790829,311250282,648445560,121432662,2948976,3859989,103751392,92554910,11494398,21508554]⟩,⟨[fr96,fr1,fr26,fr27,fr3,fr4,fr6,fr7,fr30,fr187,fr179,fr188,fr189,fr191,fr67,fr193,fr194,fr196],[1051,856453594,169722837,255494947,1260057563,1111110894,2265052140,9753094162,5211827085,44976766,2690600809,1233199539,9745993020,1800944457,516562296,7103153936,66434366,126420325]⟩,⟨[fr96,fr1,fr26,fr27,fr44,fr2,fr3,fr4,fr41,fr187,fr205,fr189,fr191,fr67,fr42,fr206,fr52,fr207],[30,24446820,4844610,7292910,246033128,18859050,35967390,31715820,83954145,12335350,92187924,449135276,69449460,14744880,19299945,3700605,566336910,112072014]⟩,⟨[fr96,fr1,fr26,fr27,fr19,fr3,fr4,fr41,fr212,fr187,fr179,fr189,fr191,fr67,fr42,fr213,fr214,fr215],[2,1629788,322974,486194,12986278,2397826,2114388,5596943,19227752,18528050,51791474,38119080,7097034,982992,1286663,6259746,607624,493414]⟩,⟨[fr96,fr1,fr26,fr27,fr44,fr19,fr3,fr4,fr6,fr29,fr41,fr30,fr187,fr179,fr188,fr189,fr67,fr216],[6,4889364,968922,1458582,63875906,9964538,7193478,6343164,3422355,1480242,9508485,4854896,16002280,44632186,20911382,51200248,2948976,9449166]⟩,⟨[fr96,fr26,fr27,fr44,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr178,fr179,fr109,fr110,fr73,fr217],[10,1614870,2430970,92549718,14533792,14543262,74106194,10571940,2467070,3258011,18293389,6460884,43047662,(-49508546),(-63924372),(-8148940),4914960,10709361]⟩,⟨[fr96,fr27,fr44,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr178,fr179,fr109,fr110,fr73,fr218,fr13],[10,2430970,92549718,14533792,14543262,74106194,10571940,2467070,3258011,18293389,6460884,43047662,(-49508546),(-63924372),(-8148940),4914960,10709361,1614870]⟩,⟨[fr96,fr26,fr27,fr44,fr19,fr3,fr4,fr6,fr29,fr41,fr30,fr187,fr179,fr188,fr109,fr110,fr73,fr219],[6,968922,1458582,63875906,9964538,7193478,6343164,3422355,1480242,9508485,4854896,16002280,44632186,20911382,46310884,(-4889364),2948976,9449166]⟩,⟨[fr96,fr26,fr27,fr44,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr178,fr179,fr111,fr112,fr73,fr220],[30,4844610,7292910,277649154,43601376,43629786,222318582,31715820,7401210,9774033,54880167,19382652,129142986,(-148525638),(-183624176),8148940,14744880,32128083]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr96,fr2,fr20,fr68,fr4,fr5,fr179,fr111,fr112,fr73,fr228,fr13,fr72,fr229,fr52,fr59,fr231,fr83],[30,416819646,11817168,47784558,31715820,7401210,95549646,304526392,8148940,14744880,(-8551131),4844610,7292910,406792140,301186578,167908290,95549646,64654200]⟩,⟨[fr96,fr44,fr2,fr3,fr4,fr5,fr6,fr179,fr111,fr112,fr73,fr228,fr13,fr72,fr52,fr59,fr231,fr233],[3,40679214,52420593,3596739,3171582,740121,6465420,23890332,59123374,814894,1474488,(-3244341),484461,729291,49232481,16790829,23890332,64571493]⟩,⟨[fr96,fr2,fr3,fr68,fr4,fr5,fr6,fr179,fr111,fr112,fr73,fr228,fr13,fr72,fr52,fr59,fr246,fr193],[15,51601551,14431023,3552672,15857910,3700605,32327100,7095609,70904768,4074470,7372440,(-14445369),2422305,3646455,130253682,83954145,94602426,101698035]⟩,⟨[fr96,fr44,fr2,fr3,fr4,fr5,fr6,fr179,fr111,fr112,fr73,fr228,fr13,fr72,fr52,fr59,fr246,fr241],[24,325433712,419364744,28773912,25372656,5920968,51723360,(-67163316),(-43584952),6519152,11795904,38616765,3875688,5834328,393859848,134326632,67163316,258285972]⟩,⟨[fr96,fr44,fr2,fr18,fr20,fr68,fr4,fr5,fr64,fr179,fr111,fr112,fr73,fr228,fr13,fr72,fr83,fr108],[30,406792140,172744362,24247134,93175596,129142986,31715820,7401210,167908290,(-148525638),(-183624176),8148940,14744880,32128083,4844610,7292910,64654200,148525638]⟩,⟨[fr96,fr2,fr3,fr4,fr6,fr29,fr212,fr179,fr111,fr112,fr73,fr228,fr13,fr72,fr57,fr58,fr59,fr253],[3,68911662,3596739,3171582,6465420,740121,39434820,32771784,76886278,814894,1474488,(-4724583),484461,729291,9797661,32031663,16790829,79373913]⟩,⟨[fr96,fr26,fr27,fr44,fr19,fr3,fr4,fr6,fr29,fr41,fr30,fr187,fr179,fr188,fr111,fr112,fr73,fr254],[6,968922,1458582,63875906,9964538,7193478,6343164,3422355,1480242,9508485,4854896,16002280,44632186,20911382,47940672,1629788,2948976,9449166]⟩,⟨[fr96,fr26,fr27,fr44,fr2,fr20,fr4,fr5,fr6,fr41,fr30,fr97,fr187,fr178,fr179,fr188,fr114,fr73],[7,1130409,1701679,73325880,38705539,21888125,7400358,1726949,4462097,10623883,5976945,938812,6452028,15140258,(-1761119),12084453,4765446,3440472]⟩,⟨[fr258,fr26,fr27,fr40,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr97,fr98,fr99,fr79,fr100],[15,1786710,4368345,47628975,82866462,41479904,46179643,49229196,65249211,9153570,3707550,29715240,27110075,16396140,100623066,9673773,7016895,73289718]⟩,⟨[fr258,fr27,fr40,fr2,fr46,fr20,fr4,fr5,fr6,fr7,fr30,fr97,fr98,fr103,fr102,fr13,fr67,fr100],[7,2038561,43976592,43020963,1758262,14273730,4271666,1730190,13867112,46326872,28093659,7651532,38257536,21749737,3439031,833798,3274551,29851921]⟩,⟨[fr258,fr26,fr27,fr2,fr19,fr3,fr4,fr29,fr41,fr38,fr30,fr97,fr212,fr125,fr104,fr126,fr127,fr67],[2,238228,582446,50640320,21368292,2136002,1220476,494340,3962032,1436946,494340,2186152,9584024,6127516,2739154,22259802,3113205,935586]⟩,⟨[fr257,fr1,fr2,fr20,fr68,fr4,fr5,fr6,fr41,fr38,fr94,fr212,fr128,fr13,fr72,fr132,fr130,fr133],[2,2186152,10884750,2113048,4249050,1220476,494340,921405,3040627,4762776,24259540,6350530,1193524,238228,582446,8143302,935586,8143302]⟩,⟨[fr257,fr1,fr2,fr20,fr68,fr4,fr5,fr6,fr41,fr38,fr94,fr212,fr128,fr137,fr135,fr14,fr136,fr133],[2,2186152,10884750,2113048,4249050,1220476,494340,921405,3040627,4762776,24259540,6350530,1193524,8143302,238228,582446,935586,8143302]⟩,⟨[fr257,fr1,fr2,fr20,fr68,fr4,fr5,fr6,fr41,fr38,fr94,fr212,fr128,fr141,fr135,fr139,fr140,fr133],[2,2186152,10884750,2113048,4249050,1220476,494340,921405,3040627,4762776,24259540,6350530,1193524,8143302,238228,582446,935586,8143302]⟩,⟨[fr257,fr40,fr2,fr20,fr68,fr4,fr5,fr6,fr8,fr93,fr212,fr128,fr158,fr159,fr160,fr161,fr162,fr133],[2,6199018,10166629,2113048,4249050,1220476,494340,3962032,5422015,2186152,151512,1193524,5480897,238228,582446,4639868,935586,2691846]⟩,⟨[fr258,fr1,fr27,fr18,fr20,fr68,fr4,fr5,fr41,fr30,fr98,fr212,fr178,fr260,fr179,fr102,fr13,fr67],[2,2186152,582446,44137557,24062229,2801153,1220476,494340,3962032,973322,17030054,18049069,11698539,14499493,(-12671861),5125321,238228,935586]⟩,⟨[fr258,fr1,fr26,fr27,fr40,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr98,fr178,fr179,fr180,fr34],[5,5465380,595570,1456115,37626062,5872417,7470112,38159469,3051190,1235850,370296,9534784,2680169,28075642,21749737,(-24429906),5563556,2338965]⟩,⟨[fr258,fr1,fr2,fr20,fr4,fr5,fr6,fr98,fr178,fr179,fr181,fr13,fr72,fr73,fr183,fr52,fr59,fr265],[4,4372304,8986204,28383440,2440952,988680,7924064,16028108,16327722,(-16327722),3914811,476456,1164892,1871172,34389120,456316,21688060,29028782]⟩,⟨[fr258,fr1,fr40,fr2,fr18,fr20,fr68,fr4,fr5,fr64,fr98,fr179,fr181,fr13,fr72,fr73,fr83,fr108],[5,5465380,15876325,27622154,4789943,16409732,21749737,3051190,1235850,27110075,28075642,(-24429906),5563556,595570,1456115,2338965,9905080,24429906]⟩,⟨[fr258,fr1,fr2,fr20,fr68,fr4,fr5,fr6,fr98,fr212,fr179,fr181,fr13,fr72,fr73,fr57,fr58,fr59],[5,5465380,43498479,16409732,21749737,3051190,1235850,9905080,28075642,15876325,(-24429906),5563556,595570,1456115,2338965,(-20666268),(-24429906),27110075]⟩,⟨[fr258,fr1,fr26,fr18,fr20,fr68,fr4,fr5,fr6,fr7,fr30,fr98,fr212,fr179,fr184,fr14,fr17,fr267],[2,2186152,238228,58637050,12363690,14499692,1220476,494340,3962032,70670032,27171354,46029040,6350530,(-27171354),5125321,582446,935586,28998986]⟩,⟨[fr258,fr1,fr26,fr40,fr2,fr3,fr4,fr5,fr6,fr179,fr189,fr184,fr14,fr17,fr268,fr52,fr59,fr269],[2,2186152,238228,6350530,35012544,2136002,1220476,494340,3962032,16327722,40969112,(-2124525),582446,935586,43499474,32883602,10844030,16327722]⟩,⟨[fr258,fr1,fr26,fr40,fr2,fr3,fr4,fr5,fr6,fr98,fr179,fr184,fr14,fr17,fr52,fr59,fr273,fr274],[8,8744608,952912,25402120,140050176,8544008,4881904,1977360,15848128,10121448,(-21688060),13251637,2329784,3742344,131534408,43376120,21688060,86998948]⟩,⟨[fr258,fr1,fr26,fr40,fr2,fr18,fr20,fr68,fr4,fr5,fr64,fr98,fr179,fr184,fr14,fr17,fr83,fr108],[5,5465380,595570,15876325,27622154,4789943,16409732,21749737,3051190,1235850,27110075,28075642,(-24429906),5563556,1456115,2338965,9905080,24429906]⟩,⟨[fr258,fr1,fr26,fr2,fr20,fr68,fr4,fr5,fr6,fr98,fr212,fr179,fr184,fr14,fr17,fr57,fr58,fr59],[5,5465380,595570,43498479,16409732,21749737,3051190,1235850,9905080,28075642,15876325,(-24429906),5563556,1456115,2338965,(-20666268),(-24429906),27110075]⟩,⟨[fr258,fr1,fr27,fr40,fr3,fr4,fr6,fr29,fr41,fr30,fr212,fr187,fr179,fr188,fr189,fr190,fr13,fr17],[6,6558456,1747338,26212348,6408006,3661428,2081493,1483020,9804603,4307628,10540002,16217740,45828612,20950794,51727268,(-9339615),714684,2806758]⟩,⟨[fr258,fr1,fr26,fr27,fr2,fr3,fr4,fr29,fr38,fr30,fr212,fr187,fr179,fr188,fr189,fr191,fr67,fr35],[486,531234936,57889404,141534378,2568928788,519048486,296575668,66637188,184758384,638488862,4407576560,2530323422,7286555752,689972870,6472039140,1184408271,227347398,53487432]⟩,⟨[fr258,fr1,fr26,fr27,fr44,fr18,fr19,fr46,fr3,fr4,fr41,fr188,fr189,fr191,fr67,fr42,fr194,fr275],[2,2186152,238228,582446,18906762,73557604,1583118,2471700,2136002,1220476,5422015,26214522,8313668,4596225,935586,1459983,247170,25257292]⟩,⟨[fr258,fr1,fr26,fr27,fr3,fr4,fr41,fr212,fr179,fr189,fr191,fr67,fr42,fr192,fr194,fr207,fr52,fr276],[62,67770712,7385068,18055826,66216062,37834756,168082465,10960320,905668491,2069060690,326895795,29003166,45259473,644632971,26103552,458726861,1008431342,36882564]⟩,⟨[fr258,fr1,fr26,fr27,fr40,fr2,fr3,fr4,fr41,fr179,fr189,fr191,fr67,fr42,fr192,fr207,fr52,fr277],[2,2186152,238228,582446,17194560,35012544,2136002,1220476,5422015,8163861,24641390,2124525,935586,1459983,8163861,19007891,32883602,494340]⟩,⟨[fr258,fr1,fr26,fr27,fr2,fr3,fr4,fr6,fr212,fr179,fr189,fr191,fr67,fr194,fr207,fr57,fr58,fr59],[2,2186152,238228,582446,84368208,2136002,1220476,3962032,59736804,26214522,60742712,4596225,935586,247170,53386274,(-26853202),23742822,10844030]⟩,⟨[fr258,fr1,fr26,fr27,fr2,fr3,fr4,fr41,fr179,fr189,fr191,fr67,fr42,fr281,fr52,fr246,fr193,fr282],[18,19675368,2144052,5242014,153013268,19224018,10984284,48798135,75771876,226366764,41366025,8420274,13139847,125824138,261617734,106632246,160158822,2224530]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr258,fr1,fr26,fr27,fr2,fr3,fr4,fr41,fr187,fr179,fr189,fr191,fr67,fr42,fr281,fr52,fr207,fr283],[6,6558456,714684,1747338,19927414,6408006,3661428,16266045,33629622,93473766,77370048,13788675,2806758,4379949,8630834,122111840,2871690,741510]⟩,⟨[fr258,fr1,fr26,fr27,fr40,fr2,fr3,fr4,fr41,fr212,fr187,fr179,fr189,fr191,fr67,fr42,fr213,fr215],[6,6558456,714684,1747338,52741156,6591972,6408006,3661428,16266045,98650806,55317682,155666256,115002788,21203775,2806758,4379949,17701890,1483020]⟩,⟨[fr258,fr1,fr26,fr27,fr40,fr3,fr4,fr6,fr29,fr41,fr30,fr212,fr187,fr179,fr188,fr189,fr67,fr216],[6,6558456,714684,1747338,26212348,6408006,3661428,2081493,1483020,9804603,4307628,10540002,16217740,45828612,20950794,51727268,2806758,9339615]⟩,⟨[fr258,fr26,fr27,fr40,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr178,fr179,fr109,fr110,fr73,fr217],[5,595570,1456115,37626062,5872417,7470112,38159469,3051190,1235850,370296,9534784,2680169,21749737,(-24429906),(-33541022),(-5465380),2338965,5563556]⟩,⟨[fr258,fr27,fr40,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr178,fr179,fr109,fr110,fr73,fr218,fr13],[5,1456115,37626062,5872417,7470112,38159469,3051190,1235850,370296,9534784,2680169,21749737,(-24429906),(-33541022),(-5465380),2338965,5563556,595570]⟩,⟨[fr258,fr26,fr27,fr40,fr3,fr4,fr6,fr29,fr41,fr30,fr212,fr187,fr179,fr188,fr109,fr110,fr73,fr219],[6,714684,1747338,26212348,6408006,3661428,2081493,1483020,9804603,4307628,10540002,16217740,45828612,20950794,45168812,(-6558456),2806758,9339615]⟩,⟨[fr258,fr26,fr27,fr40,fr2,fr18,fr20,fr4,fr5,fr6,fr41,fr30,fr178,fr179,fr111,fr112,fr73,fr220],[15,1786710,4368345,112878186,17617251,22410336,114478407,9153570,3707550,1110888,28604352,8040507,65249211,(-73289718),(-95157686),5465380,7016895,16690668]⟩,⟨[fr258,fr40,fr2,fr68,fr4,fr5,fr6,fr7,fr30,fr187,fr179,fr188,fr111,fr112,fr73,fr228,fr13,fr72],[21,97340260,177247851,22428021,12814998,5190570,41601336,10250088,41370801,30659695,50608284,53548734,50568238,7651532,9823653,(-11093502),2501394,6115683]⟩,⟨[fr258,fr26,fr27,fr40,fr3,fr4,fr6,fr29,fr41,fr30,fr212,fr187,fr179,fr188,fr111,fr112,fr73,fr254],[6,714684,1747338,26212348,6408006,3661428,2081493,1483020,9804603,4307628,10540002,16217740,45828612,20950794,47354964,2186152,2806758,9339615]⟩,⟨[fr258,fr26,fr27,fr40,fr2,fr18,fr20,fr68,fr4,fr5,fr41,fr30,fr97,fr178,fr179,fr188,fr114,fr73],[3,357342,873669,13822066,21178711,22137328,7465843,2077304,1830714,741510,5943048,1459983,957994,4296271,(-5756254),11127112,2321234,1403379]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr96,fr1,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr98,fr128,fr13,fr72,fr129,fr130,fr131],[60,48893640,813584280,345488724,160433128,185112416,57838860,129773640,63431640,14802420,129308400,111938860,334652592,128512332,9689220,14585820,74262819,29489760,74262819]⟩,⟨[fr96,fr1,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr98,fr128,fr134,fr135,fr14,fr136,fr131],[60,48893640,813584280,345488724,160433128,185112416,57838860,129773640,63431640,14802420,129308400,111938860,334652592,128512332,74262819,9689220,14585820,29489760,74262819]⟩,⟨[fr96,fr1,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr41,fr30,fr98,fr128,fr138,fr135,fr139,fr140,fr131],[60,48893640,813584280,345488724,74227528,271318016,57838860,129773640,63431640,14802420,129308400,25733260,334652592,128512332,74262819,9689220,14585820,29489760,74262819]⟩,⟨[fr96,fr44,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr97,fr128,fr72,fr154,fr155,fr156,fr157,fr131],[60,813584280,345488724,160433128,185112416,57838860,129773640,63431640,14802420,129308400,111938860,48893640,128512332,8991741,9689220,5594079,383546232,29489760,74262819]⟩,⟨[fr258,fr1,fr40,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr98,fr128,fr13,fr72,fr129,fr130,fr131],[30,32792280,95257950,165732924,82959808,92359286,31695720,63735750,18307140,7415100,59430480,54220150,168453852,66762672,3573420,8736690,36644859,14033790,36644859]⟩,⟨[fr258,fr1,fr40,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr98,fr128,fr134,fr135,fr14,fr136,fr131],[30,32792280,95257950,165732924,82959808,92359286,31695720,63735750,18307140,7415100,59430480,54220150,168453852,66762672,36644859,3573420,8736690,14033790,36644859]⟩,⟨[fr258,fr1,fr40,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr98,fr128,fr138,fr135,fr139,fr140,fr131],[30,32792280,95257950,165732924,82959808,92359286,31695720,63735750,18307140,7415100,59430480,54220150,168453852,66762672,36644859,3573420,8736690,14033790,36644859]⟩,⟨[fr258,fr40,fr2,fr18,fr46,fr20,fr68,fr4,fr5,fr6,fr30,fr97,fr142,fr13,fr72,fr155,fr156,fr157,fr131],[30,95257950,165732924,82959808,92359286,98458392,130498422,18307140,7415100,59430480,54220150,32792280,133525344,3573420,159411,8577279,201246132,14033790,36644859]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At128x65_0:Rules53 .p 128 ⟨18672444,17473531,-16410827,4325788,9234599,-13559788,-3637656,0,814894,50,246707,2155140,-4324166,1057194,161487,243097,491496⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 0 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ur ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ur ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz av ez ezr erz hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (539) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi um ut rb ez ezr erz hz.hw z0x0 z0x1 z0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 uk kwz z0x1 d1x0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d1x0 d2x0 d3x0 d4x1 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x1 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d1x0 d3x0 d4x1 d4x2 d4x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x0 d1x0 d3x0 d3x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x0 d1x0 d1x5 ve
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 24 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 z0x2 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 25 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 z0x2 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (64) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 26 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x1 z0x2 d0x0 d1x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 z0x2 d0x0 d2x0 d2x1
    ·rcases step53 r (129) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 hg z0x0 d0x0 d1x1 d1x3 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (64) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x5 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d1x0 d1x1 d1x5 d3x0 d3x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 29 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases step53 k (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 1 h.q.hv.1 h.b0 h.so d1x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 30 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 31 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 0 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·rcases step53 r (127) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 h.q.he.2 d0x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·rcases step53 r (102) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 16 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 17 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 wax3 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 d0x1
     ·rcases step53 p (1013) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 un av lm high.eq high.w2 g0x0 wax0 wax1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 r (85) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
       ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 h.q.he.2 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 d0x0 d0x3 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x2 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 29 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·rcases splitGap53 h.q.hp (by decide) (127) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 3 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 4 ζ h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d1x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 ay d4x1 d5x0
        ·rcases step53 k (256) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d4x1 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d3x1 d3x2
     ·rcases splitGap53 h.q.hp (by decide) (128) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 2 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y d0x0 d0x1 d0x2 d2x0 d2x1 d2x5 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av cm lm la high.eq high.w2 g0x1 y
theorem cLocalP64At128x65_1:Rules53 .p 128 ⟨18574273,17506272,-16441801,4249050,9336826,-13585276,-3914811,0,1093076,16760541,247170,1981016,-4156834,610238,119114,291223,467793⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 12 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 8 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (539) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 13 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi um ut rb ez ezr erz hz.hw z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ut rb ez ezr erz hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 19 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 20 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x1 z0x2
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 21 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hg ef z0x0 z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 22 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk hL hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·rcases step53 r (102) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (50) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (51) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 23 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 wax3 d1x0 d1x1 d1x5
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 20 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·rcases step53 e (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 3 h.q.hv.1 h.b0 h.so ie wax0 d0x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 24 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 24 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 25 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 d0x1
     ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut high.w2 g0x0 wax0 wax1 d0x0 d0x3 d1x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (1039) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 28 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 4 h.q.hi high.eq g0x0 d0x1 d0x2 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d3x1 d3x2 d3x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d1x0 d2x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.he.1 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av cm la high.eq high.w2 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
