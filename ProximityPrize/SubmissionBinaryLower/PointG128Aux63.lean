import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17622263 (.sub (.v 0) (.v 1))) (.mul 17622163 (.v 1))) (.mul (-16742173) (.v 2))) (.mul 5740345 (.v 3))) (.mul 8092704 (.sub (.v 4) (.v 5)))) (.mul (-13832449) (.v 6))) (.mul (-868583) (.sub (.v 7) (.v 5)))) (.mul 2541255 (.v 8))) (.mul 251664 (.v 9))) (.mul 2041680 (.v 10))) (.mul 1416800 (.v 11))) (.mul 474874 (.v 12))) (.mul 386549 (.v 13))) (.mul 72382 (.v 14))) (.mul 236130 (.v 15))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr17:FQ.R:=.le (.k 128) (.v 11)
private noncomputable def fr18:FQ.R:=.le (.mul (-6) (.k 128)) (.v 15)


private noncomputable def fr21:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def fr24:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr27:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr28:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr31:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def fr32:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def fr33:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr34:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr35:FQ.R:=.le (.k 0) (.sub (.v 16) (.v 17))
private noncomputable def fr36:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr37:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr39:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 128)
private noncomputable def fr40:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def fr41:FQ.R:=.le (.mul (-4) (.k 128)) (.v 15)
private noncomputable def fr42:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr43:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr44:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr45:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr46:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr47:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr48:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr49:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def fr50:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr51:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr52:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr54:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr55:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr56:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr57:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr58:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def fr59:FQ.R:=.le (.v 9) (.k 479)
private noncomputable def fr60:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr61:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr62:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr63:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr64:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr65:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 128)
private noncomputable def fr66:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr67:FQ.R:=.le (.v 2) (.k 35)
private noncomputable def fr68:FQ.R:=.le (.v 6) (.k 479)
private noncomputable def fr69:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr70:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr71:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr72:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def fr73:FQ.R:=.le (.add (.k 479) (.k 1)) (.v 9)
private noncomputable def fr74:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def fr75:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def fr76:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr77:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr78:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr79:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 128))
private noncomputable def fr80:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 128))
private noncomputable def fr81:FQ.R:=.le (.mul (-8) (.k 128)) (.v 14)
private noncomputable def fr82:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr83:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr84:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr85:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr86:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr87:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr88:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr89:FQ.R:=.le (.mul (-12) (.k 128)) (.v 14)

private noncomputable def fr91:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr92:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr93:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 128))
private noncomputable def fr94:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def fr95:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr96:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def fr97:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def fr98:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr100:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def fr101:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr102:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr103:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr104:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr105:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr106:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr107:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr108:FQ.R:=.le (.v 4) (.k 32)
private noncomputable def fr109:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr110:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 4)
private noncomputable def fr111:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 128))
private noncomputable def fr113:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr114:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr115:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr116:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr117:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr118:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr119:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr120:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr121:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr122:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr123:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 128))
private noncomputable def fr124:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr125:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17622263 (.sub (.v 0) (.v 1))) (.mul 17622163 (.v 1))) (.mul (-16742173) (.v 2))) (.mul 5740345 (.v 3))) (.mul 8092704 (.sub (.v 4) (.v 5)))) (.mul (-13832449) (.v 6))) (.mul (-868583) (.sub (.v 7) (.v 5)))) (.mul 2541255 (.v 8))) (.mul 50 (.v 6))) (.mul 251664 (.v 9))) (.mul 2041680 (.v 10))) (.mul (-7252480) (.v 17))) (.mul 1416800 (.v 11))) (.mul 474874 (.v 12))) (.mul 386549 (.v 13))) (.mul 72382 (.v 14))) (.mul 236130 (.v 15))) (.k 0)
private noncomputable def fr126:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr127:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 8)
private noncomputable def fr128:FQ.R:=.le (.k 128) (.v 17)
private noncomputable def fr129:FQ.R:=.le (.add (.mul (-12) (.k 128)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr130:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr131:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17622263 (.sub (.v 0) (.v 1))) (.mul 17622163 (.v 1))) (.mul (-16742173) (.v 2))) (.mul 5740345 (.v 3))) (.mul 8092704 (.sub (.v 4) (.v 5)))) (.mul (-13832449) (.v 6))) (.mul (-868583) (.sub (.v 7) (.v 5)))) (.mul 2541255 (.v 8))) (.mul 50 (.v 6))) (.mul 251664 (.v 9))) (.mul 2041680 (.v 10))) (.mul (-7252480) (.v 16))) (.mul 1416800 (.v 11))) (.mul 474874 (.v 12))) (.mul 386549 (.v 13))) (.mul 72382 (.v 14))) (.mul 236130 (.v 15))) (.k 0)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 8)
private noncomputable def fr133:FQ.R:=.le (.k 128) (.v 16)
private noncomputable def fr134:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr135:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr137:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr138:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr139:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def fr140:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def fr141:FQ.R:=.le (.mul 2 (.k 128)) (.v 16)
private noncomputable def fr142:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr143:FQ.R:=.eq (.v 16) (.mul 3 (.k 128))
private noncomputable def fr144:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr145:FQ.R:=.le (.mul 4 (.k 128)) (.v 16)
private noncomputable def fr146:FQ.R:=.le (.mul 4 (.k 128)) (.v 8)
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.k 128)) (.v 17)
private noncomputable def fr148:FQ.R:=.eq (.v 8) (.v 17)
private noncomputable def fr149:FQ.R:=.eq (.v 17) (.mul 3 (.k 128))
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 8))
private noncomputable def fr151:FQ.R:=.le (.mul 4 (.k 128)) (.v 17)
private noncomputable def fr152:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 128)
private noncomputable def fr153:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr154:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 128))) (.v 14)
private noncomputable def fr155:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr156:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def fr157:FQ.R:=.eq (.v 16) (.k 128)
private noncomputable def fr158:FQ.R:=.le (.v 3) (.k 64)
private noncomputable def fr159:FQ.R:=.le (.add (.k 64) (.k 1)) (.v 3)
private noncomputable def fr160:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr161:FQ.R:=.eq (.v 17) (.mul 2 (.k 128))
private noncomputable def fr162:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def fr163:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def fr164:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr165:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr166:FQ.R:=.le (.v 1) (.k 129)
private noncomputable def fr167:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr168:FQ.R:=.le (.add (.k 129) (.k 1)) (.v 0)
private noncomputable def fr169:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 64))
private noncomputable def fr170:FQ.R:=.le (.mul 2 (.add (.k 64) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr171:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def fr172:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr174:FQ.R:=.le (.mul 5 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr176:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr177:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr178:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr179:FQ.R:=.le (.mul (-5) (.k 128)) (.v 14)
private noncomputable def fr180:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr181:FQ.R:=.le (.v 18) (.k 128)
private noncomputable def fr182:FQ.R:=.le (.mul (-2) (.k 128)) (.v 15)
private noncomputable def fr183:FQ.R:=.le (.mul 2 (.k 128)) (.v 12)
private noncomputable def fr184:FQ.R:=.le (.mul 0 (.k 128)) (.v 15)
private noncomputable def fr185:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def fr186:FQ.R:=.le (.mul 3 (.k 128)) (.v 15)
private noncomputable def fr187:FQ.R:=.le (.mul 4 (.k 128)) (.v 12)
private noncomputable def fr188:FQ.R:=.le (.mul 3 (.k 128)) (.v 13)
private noncomputable def fr189:FQ.R:=.le (.mul 15 (.k 128)) (.v 15)
private noncomputable def fr190:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def fr191:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr192:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17622263 (.sub (.v 0) (.v 1))) (.mul 17622163 (.v 1))) (.mul (-16742173) (.v 2))) (.mul 5740345 (.v 3))) (.mul 8092704 (.sub (.v 4) (.v 5)))) (.mul (-13832449) (.v 6))) (.mul (-868583) (.sub (.v 7) (.v 5)))) (.mul 2541255 (.v 8))) (.mul 50 (.v 6))) (.mul 251664 (.v 9))) (.mul 2041680 (.v 10))) (.mul (-7252480) (.v 18))) (.mul 1416800 (.v 11))) (.mul 474874 (.v 12))) (.mul 386549 (.v 13))) (.mul 72382 (.v 14))) (.mul 236130 (.v 15))) (.k 0)
private noncomputable def fr193:FQ.R:=.le (.k 128) (.v 18)

private noncomputable def fr195:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 18))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr196:FQ.R:=.le (.k 128) (.v 0)
private noncomputable def fr197:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr198:FQ.R:=.le (.v 1) (.k 128)
private noncomputable def fr199:FQ.R:=.le (.v 1) (.mul 2 (.k 128))
private noncomputable def fr200:FQ.R:=.le (.v 1) (.mul 3 (.k 128))

private noncomputable def fr202:FQ.R:=.le (.mul 4 (.v 16)) (.v 12)
private noncomputable def fr203:FQ.R:=.le (.mul 2 (.k 128)) (.v 14)
private noncomputable def fr204:FQ.R:=.le (.v 18) (.mul 2 (.k 128))
private noncomputable def fr205:FQ.R:=.le (.v 17) (.mul 2 (.k 128))

private noncomputable def fr207:FQ.R:=.le (.mul 9 (.k 128)) (.v 14)
private noncomputable def fr208:FQ.R:=.le (.v 18) (.mul 3 (.k 128))
private noncomputable def fr209:FQ.R:=.eq (.v 18) (.k 128)
private noncomputable def fr210:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 18)) (.k 128))

private noncomputable def fr212:FQ.R:=.le (.v 19) (.mul 3 (.k 128))
private noncomputable def fr213:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr214:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 128))
private noncomputable def fr215:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr216:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr217:FQ.R:=.le (.sub (.v 18) (.k 128)) (.v 12)
private noncomputable def fr218:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr219:FQ.R:=.eq (.v 17) (.k 128)
private noncomputable def fr220:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr221:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr222:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr223:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr224:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr225:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr226:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 19))) (.v 14)
private noncomputable def fr227:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr228:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr229:FQ.R:=.le (.sub (.v 19) (.k 128)) (.v 12)
private noncomputable def fr230:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr231:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr232:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 17)) (.k 128))
private noncomputable def fr233:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def fr234:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 13)
private noncomputable def fr235:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr236:FQ.R:=.le (.add (.mul (-3) (.k 128)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr237:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr238:FQ.R:=.le (.mul 4 (.v 17)) (.v 18)
private noncomputable def fr239:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr240:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr241:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 16)) (.k 128))
private noncomputable def fr242:FQ.R:=.le (.mul 4 (.v 16)) (.v 18)
private noncomputable def fr243:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr244:FQ.R:=.le (.k 128) (.v 7)
private noncomputable def fr245:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr246:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr247:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 128))
private noncomputable def fr248:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 128))


private noncomputable def fr251:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 128))
private noncomputable def fr252:FQ.R:=.le (.v 4) (.k 127)
private noncomputable def fr253:FQ.R:=.le (.add (.k 127) (.k 1)) (.v 0)
private noncomputable def fr254:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 63))
private noncomputable def fr255:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr256:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def fr257:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 128))
private noncomputable def fr258:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr259:FQ.R:=.le (.k 3) (.v 6)




private noncomputable def fr264:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr265:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 16)) (.v 4))
private noncomputable def fr266:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 128))
private noncomputable def fr267:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def fr268:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 128))
private noncomputable def fr269:FQ.R:=.le (.mul (-3) (.k 128)) (.v 14)
private noncomputable def fr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 128))
private noncomputable def fr271:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def fr272:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def fr273:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr274:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr275:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr276:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def fr277:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr278:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr279:FQ.R:=.le (.v 9) (.k 373)
private noncomputable def fr280:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr281:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 9)
private noncomputable def fr282:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr283:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr284:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def fr285:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr286:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr287:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def fr288:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr289:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr290:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr291:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr292:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr293:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr294:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)

private noncomputable def fr296:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr297:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17811183 (.sub (.v 0) (.v 1))) (.mul 17760771 (.v 1))) (.mul (-16682566) (.v 2))) (.mul 5538097 (.v 3))) (.mul 8245902 (.sub (.v 4) (.v 5)))) (.mul (-13783400) (.v 6))) (.mul (-762262) (.sub (.v 7) (.v 5)))) (.mul 3049343 (.v 8))) (.mul 250772 (.v 9))) (.mul 2338209 (.v 10))) (.mul 1629202 (.v 11))) (.mul 466001 (.v 12))) (.mul 308541 (.v 13))) (.mul 63522 (.v 14))) (.mul 271530 (.v 15))) (.k 0)
private noncomputable def fr298:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def fr299:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17811183 (.sub (.v 0) (.v 1))) (.mul 17760771 (.v 1))) (.mul (-16682566) (.v 2))) (.mul 5538097 (.v 3))) (.mul 8245902 (.sub (.v 4) (.v 5)))) (.mul (-13783400) (.v 6))) (.mul (-762262) (.sub (.v 7) (.v 5)))) (.mul 3049343 (.v 8))) (.mul 16682716 (.v 6))) (.mul 250772 (.v 9))) (.mul 2338209 (.v 10))) (.mul (-7434229) (.v 17))) (.mul 1629202 (.v 11))) (.mul 466001 (.v 12))) (.mul 308541 (.v 13))) (.mul 63522 (.v 14))) (.mul 271530 (.v 15))) (.k 0)
private noncomputable def fr300:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17811183 (.sub (.v 0) (.v 1))) (.mul 17760771 (.v 1))) (.mul (-16682566) (.v 2))) (.mul 5538097 (.v 3))) (.mul 8245902 (.sub (.v 4) (.v 5)))) (.mul (-13783400) (.v 6))) (.mul (-762262) (.sub (.v 7) (.v 5)))) (.mul 3049343 (.v 8))) (.mul 16682716 (.v 6))) (.mul 250772 (.v 9))) (.mul 2338209 (.v 10))) (.mul (-7434229) (.v 16))) (.mul 1629202 (.v 11))) (.mul 466001 (.v 12))) (.mul 308541 (.v 13))) (.mul 63522 (.v 14))) (.mul 271530 (.v 15))) (.k 0)
private noncomputable def fr301:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def fr302:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fr303:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr304:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr305:FQ.R:=.le (.mul (-9) (.k 128)) (.v 14)
private noncomputable def fr306:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def fr307:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def fr308:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr309:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def fr310:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr311:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def fr312:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr313:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr314:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr315:FQ.R:=.le (.v 9) (.k 399)
private noncomputable def fr316:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 9)
private noncomputable def fr317:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def fr318:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr319:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr114,fr95],[1,1]⟩,⟨[fr139,fr140],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr95,fr96,fr97],[2,1,1]⟩,⟨[fr167,fr168,fr169],[1,1,1]⟩,⟨[fr196,fr197,fr198],[4,1,1]⟩,⟨[fr196,fr197,fr199],[4,1,1]⟩,⟨[fr196,fr197,fr200],[4,1,1]⟩,⟨[fr167,fr114,fr223],[1,1,1]⟩,⟨[fr167,fr253,fr254],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr21,fr152],[1,1]⟩,⟨[fr79,fr87],[1,1]⟩,⟨[fr87,fr79],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr162,fr79,fr163,fr164,fr165,fr166],[12,1,6,(-6),2,10]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr25,fr91,fr92,fr93,fr94],[4,4,4,1,4]⟩,⟨[fr283,fr63,fr284,fr285,fr286,fr280,fr287],[7,6,8,2,3,3,12]⟩,⟨[fr283,fr2,fr290,fr291,fr69,fr292],[2,1,1,1,(-3),1]⟩,⟨[fr283,fr63,fr284,fr285,fr286,fr280,fr317],[19,6,8,2,3,3,12]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr24,fr25,fr26,fr255,fr256,fr257,fr258],[14,4,2,2,2,6,1,2]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr9,fr3,fr24,fr25,fr26,fr27,fr28,fr29,fr30],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr63,fr64,fr65,fr66,fr67,fr68,fr69,fr70,fr71],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[fr3,fr24,fr43,fr25,fr243,fr244,fr245,fr246,fr247],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr24,fr43,fr25,fr243,fr244,fr245,fr246,fr248],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr24,fr43,fr25,fr243,fr244,fr246,fr251,fr252],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr24,fr25,fr243,fr244,fr245,fr246,fr251,fr259],[14,6,2,2,2,5,(-1),1,1]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[1,2541255,11013335,10923125,80,100,1416800,251664,2041680,7224481,7224301,6608148,(-5739825),474874,386549,72382,236130]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr17,fr18],[1,2541255,11013335,10923125,80,100,251664,2041680,7224481,7224301,6608148,(-5739825),474874,386549,72382,1416800,236130]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr73,fr74],[4,10165020,1899496,1546196,17257588,79664376,400,5667200,8166720,28896484,9175724,28896484,868583,289528,944520,1006656,26435712]⟩,⟨[fr0,fr1,fr31,fr32,fr3,fr33,fr77,fr51,fr78,fr37,fr10,fr11,fr38,fr39,fr40,fr17,fr18],[4,10165020,1899496,1546196,15600160,400,15169436,113472,335552,28090740,8763364,18475692,28093140,(-9095865),289528,5667200,944520]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr7,fr98,fr99,fr100,fr41,fr101,fr60,fr84,fr102],[4,10165020,1899496,17621408,44053340,8811504,8811904,5667200,1006656,289528,(-2202977),1546196,944520,37708388,31721076,12563044,8166720]⟩,⟨[fr0,fr1,fr31,fr2,fr103,fr33,fr6,fr7,fr8,fr98,fr99,fr100,fr41,fr101,fr60,fr84,fr104],[4,10165020,1899496,70486252,2400,400,5667200,1006656,8166720,289528,(-6608329),1546196,944520,55329796,66968692,28896484,26433312]⟩,⟨[fr0,fr1,fr31,fr2,fr25,fr5,fr6,fr7,fr8,fr98,fr99,fr100,fr41,fr101,fr60,fr84,fr108],[4,10165020,1899496,44053340,8811504,8811904,5667200,1006656,8166720,289528,(-2202977),1546196,944520,55329796,31721076,28896484,17621408]⟩,⟨[fr0,fr1,fr31,fr3,fr25,fr5,fr6,fr7,fr8,fr37,fr98,fr99,fr100,fr41,fr84,fr109,fr110],[4,10165020,1899496,156119568,41939216,41939616,5667200,1006656,8166720,55329796,289528,(-10484905),1546196,944520,28896484,99383136,70836100]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr33,fr6,fr7,fr8,fr98,fr99,fr100,fr41,fr101,fr60,fr84,fr111],[4,10165020,1899496,26433312,70488652,400,5667200,1006656,8166720,289528,(-1),1546196,944520,28896484,66968692,28896484,26435712]⟩,⟨[fr0,fr1,fr31,fr2,fr33,fr6,fr7,fr8,fr112,fr98,fr100,fr41,fr82,fr118,fr84,fr85,fr119],[2,5082510,949748,35244326,200,2833600,503328,4083360,3612060,144764,773098,472260,33484346,13833049,14448242,27664898,28281291]⟩,⟨[fr0,fr1,fr31,fr2,fr33,fr6,fr7,fr8,fr120,fr112,fr98,fr100,fr41,fr82,fr84,fr85,fr121],[1,2541255,474874,11013235,100,1416800,251664,2041680,6608928,1806030,72382,386549,236130,(-3699804),7224121,13832449,7224121]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr7,fr51,fr115,fr37,fr120,fr122,fr112,fr98,fr17,fr18],[1,2541255,474874,386549,4026610,13594953,100,251664,2041680,3140761,9805839,3468167,7224121,1806030,72382,1416800,236130]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr7,fr51,fr115,fr37,fr120,fr122,fr98,fr123,fr124],[1,2541255,474874,386549,4026610,13594953,100,1416800,251664,2041680,3140761,9805839,3468167,7224121,72382,1806030,236130]⟩,⟨[fr297,fr1,fr2,fr3,fr33,fr6,fr7,fr8,fr50,fr115,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[2,6098686,22920824,6799990,100824,3258404,501544,4676418,7484239,1198,7483041,12599520,(-11074996),932002,617082,127044,543060]⟩,⟨[fr297,fr1,fr2,fr3,fr33,fr7,fr8,fr50,fr115,fr10,fr11,fr12,fr13,fr14,fr15,fr17,fr18],[2,6098686,22920824,6799990,100824,501544,4676418,7484239,1198,7483041,12599520,(-11074996),932002,617082,127044,3258404,543060]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr73,fr74],[2,6098686,932002,617082,9168948,38952114,100824,3258404,4676418,14967280,3430572,14967280,381131,127044,543060,501544,12600718]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr3,fr24,fr33,fr77,fr51,fr78,fr10,fr11,fr39,fr40,fr17,fr18],[12,36592116,5592012,3702492,7188,208764160,78138976,604944,34635144,3984396,1003088,29618400,135789588,(-26645171),762264,19550424,3258360]⟩,⟨[fr297,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr7,fr98,fr99,fr100,fr41,fr101,fr60,fr84,fr160],[12,36592116,5592012,50395684,138129888,24596492,25201436,19550424,3009264,762264,(-6300365),3702492,3258360,115005116,99385048,89803680,28058508]⟩,⟨[fr297,fr1,fr31,fr2,fr103,fr33,fr6,fr7,fr8,fr98,fr99,fr100,fr41,fr101,fr60,fr84,fr104],[2,6098686,932002,35520344,1198,100824,3258404,501544,4676418,127044,(-3149881),617082,543060,27566800,33365132,14967280,12599520]⟩,⟨[fr297,fr1,fr31,fr47,fr3,fr25,fr5,fr6,fr7,fr8,fr37,fr112,fr98,fr100,fr41,fr84,fr107],[2,6098686,932002,21837169,27500495,13683175,13783999,3258404,501544,4676418,5729631,3741819,127044,617082,543060,14967280,28751279]⟩,⟨[fr297,fr1,fr31,fr2,fr33,fr6,fr7,fr8,fr112,fr98,fr100,fr41,fr82,fr118,fr84,fr85,fr119],[2,6098686,932002,35521542,100824,3258404,501544,4676418,3741819,127044,617082,543060,33365132,13783999,14967280,27566800,28751279]⟩,⟨[fr297,fr1,fr31,fr2,fr33,fr6,fr7,fr8,fr120,fr112,fr98,fr100,fr41,fr82,fr84,fr85,fr121],[2,6098686,932002,22920824,100824,3258404,501544,4676418,12600718,3741819,127044,617082,543060,(-6803584),14967280,27566800,14967280]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr7,fr51,fr115,fr37,fr120,fr122,fr112,fr98,fr17,fr18],[2,6098686,932002,617082,8174216,27346128,100824,501544,4676418,5614444,19392584,6986274,14967280,3741819,127044,3258404,543060]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr7,fr51,fr115,fr37,fr120,fr122,fr98,fr123,fr124],[2,6098686,932002,617082,8174216,27346128,100824,3258404,501544,4676418,5614444,19392584,6986274,14967280,127044,3741819,543060]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr31,fr32,fr43,fr3,fr24,fr44,fr33,fr6,fr45,fr10,fr11,fr39,fr40,fr41,fr46,fr42],[36,91485180,17095464,13915764,192067040,842757052,102328884,24801452,3600,51004800,20498068,78870276,582453888,(-109085185),2605752,8500680,1658848,4083360]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr46,fr49],[4,10165020,1899496,1546196,5513268,27055608,400,5667200,41535552,8166720,8763364,29308844,18829924,(-20738073),289528,944520,335552,46568832]⟩,⟨[fr0,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr48,fr50,fr51,fr11,fr39,fr40,fr41,fr52,fr53],[4,10165020,1899496,1546196,12585600,7813324,36235532,400,5667200,5033280,8763364,14448242,56635392,(-10773625),289528,944520,6281522,503328]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr3,fr33,fr6,fr48,fr8,fr9,fr10,fr11,fr39,fr40,fr41,fr54],[4,10165020,1899496,1546196,7547520,17879884,23562580,400,5667200,15099840,8166720,28896484,28896484,16369152,(-10773625),289528,944520,503328]⟩,⟨[fr0,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr8,fr51,fr10,fr11,fr39,fr40,fr41,fr55,fr56],[4,10165020,1899496,1546196,2400,7813324,38662420,400,5667200,4998482,3168238,11280004,41535552,(-10773625),289528,944520,7549920,503328]⟩,⟨[fr0,fr1,fr31,fr32,fr33,fr6,fr48,fr50,fr51,fr39,fr40,fr41,fr52,fr57,fr58,fr59,fr60,fr61],[244,620066220,115869256,94317956,24400,345699200,2819546080,3198895926,881342762,(-828124587),17661208,57615720,383172842,35244326,502081128,9082636,4085090212,2141096922]⟩,⟨[fr0,fr1,fr31,fr32,fr33,fr6,fr48,fr51,fr37,fr39,fr40,fr41,fr52,fr57,fr58,fr59,fr60,fr62],[508,1290957540,241235992,196366892,50800,719734400,10065475840,1834926734,6397791852,(-3035151159),36770056,119954040,797753294,125818448,4191771456,123791584,2107232032,1153484508]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr57,fr72],[4,10165020,1899496,1546196,4674388,38391480,400,5667200,40266240,8166720,8763364,29308844,18829924,(-11714617),289528,944520,503328,3763968]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr46,fr57,fr75],[36,91485180,17095464,13915764,48780532,627387000,3600,51004800,73500480,78870276,263779596,169469316,8656127,2605752,8500680,2684416,503328,368786688]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr11,fr39,fr40,fr41,fr76],[4,10165020,1899496,1546196,10976980,24516984,400,5667200,35232960,8166720,8763364,16703660,18829924,6302592,(-10773625),289528,944520,503328]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr33,fr6,fr48,fr50,fr51,fr78,fr37,fr80,fr81,fr52,fr49,fr60,fr18],[4,10165020,1899496,1546196,18475692,400,5667200,46568832,8763364,16461554,335552,28090740,(-20738073),289528,16348082,46568832,38877952,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr2,fr33,fr6,fr8,fr78,fr80,fr81,fr49,fr82,fr83,fr84,fr85,fr86,fr18],[4,10165020,1899496,1546196,18478092,400,5667200,113472,335552,(-20738073),289528,46568832,66968692,46568832,32923108,55329796,101901028,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr48,fr50,fr51,fr11,fr80,fr81,fr52,fr53,fr18],[4,10165020,1899496,1546196,12585600,7813324,36235532,400,5667200,5033280,8763364,14448242,56635392,(-10773625),289528,6281522,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr3,fr33,fr6,fr48,fr8,fr9,fr10,fr11,fr80,fr81,fr54,fr18],[4,10165020,1899496,1546196,7547520,17879884,23562580,400,5667200,15099840,8166720,28896484,28896484,16369152,(-10773625),289528,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr8,fr51,fr10,fr11,fr80,fr81,fr55,fr56,fr18],[4,10165020,1899496,1546196,2400,7813324,38662420,400,5667200,4998482,3168238,11280004,41535552,(-10773625),289528,7549920,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr78,fr37,fr10,fr80,fr81,fr57,fr18],[100,254125500,47487400,38654900,102744820,1014991864,10000,141680000,931376640,189112128,173916484,627328,770360780,451928260,(-266203985),7238200,11642208,23613000]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr11,fr80,fr81,fr76,fr18],[4,10165020,1899496,1546196,10976980,24516984,400,5667200,35232960,8166720,8763364,16703660,18829924,6302592,(-10773625),289528,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr33,fr6,fr48,fr50,fr51,fr78,fr37,fr88,fr89,fr52,fr49,fr60,fr18],[4,10165020,1899496,1546196,18475692,400,5667200,46568832,8763364,16461554,335552,28090740,20738073,289528,16348082,46568832,38877952,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr2,fr33,fr6,fr8,fr78,fr88,fr89,fr49,fr82,fr83,fr84,fr85,fr86,fr18],[4,10165020,1899496,1546196,18478092,400,5667200,113472,335552,20738073,289528,46568832,66968692,46568832,32923108,55329796,101901028,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr48,fr50,fr51,fr11,fr88,fr89,fr52,fr53,fr18],[4,10165020,1899496,1546196,12585600,7813324,36235532,400,5667200,5033280,8763364,14448242,56635392,10773625,289528,6281522,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr3,fr33,fr6,fr48,fr8,fr9,fr10,fr11,fr88,fr89,fr54,fr18],[4,10165020,1899496,1546196,7547520,17879884,23562580,400,5667200,15099840,8166720,28896484,28896484,16369152,10773625,289528,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr8,fr51,fr10,fr11,fr88,fr89,fr55,fr56,fr18],[4,10165020,1899496,1546196,2400,7813324,38662420,400,5667200,4998482,3168238,11280004,41535552,10773625,289528,7549920,503328,944520]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr78,fr37,fr10,fr88,fr89,fr57,fr18],[100,254125500,47487400,38654900,102744820,1014991864,10000,141680000,931376640,189112128,173916484,627328,770360780,451928260,266203985,7238200,11642208,23613000]⟩,⟨[fr0,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr11,fr88,fr89,fr76,fr18],[4,10165020,1899496,1546196,10976980,24516984,400,5667200,35232960,8166720,8763364,16703660,18829924,6302592,10773625,289528,503328,944520]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr34,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55],[4,10165020,1899496,54323140,1773788,12502576,12502976,5667200,8166720,1006656,17070657,289528,1546196,944520,16956788,28896484,77765640,39386148]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55,fr54],[4,10165020,1899496,52813156,17880284,10489264,10489664,5667200,8166720,17070657,289528,1546196,944520,25010036,28896484,93872136,39386148,503328]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55,fr57],[4,10165020,1899496,52813156,12847004,12167024,12167424,5667200,8166720,20006737,289528,1546196,944520,18298996,28896484,102260936,30997348,503328]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55,fr76],[4,10165020,1899496,52813156,7813724,13844784,13845184,5667200,8166720,20426177,289528,1546196,944520,11587956,28896484,100583176,32675108,503328]⟩,⟨[fr0,fr1,fr31,fr47,fr2,fr33,fr6,fr7,fr115,fr112,fr98,fr100,fr41,fr101,fr60,fr116,fr117,fr42],[12,30495060,5698488,99716736,50491620,1200,17001600,1658848,160974336,6805597,868584,4638588,2833560,59467052,200906076,87896084,6805600,1361120]⟩,⟨[fr131,fr31,fr32,fr47,fr2,fr24,fr25,fr5,fr6,fr7,fr8,fr126,fr132,fr133,fr129,fr134,fr135,fr18],[4,1899496,1546196,55329596,9169544,2824592,8811504,8811904,5667200,1006656,8166720,28896484,10165020,56571876,289528,37708388,2202977,944520]⟩,⟨[fr131,fr31,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr9,fr126,fr132,fr133,fr39,fr89,fr134,fr14,fr18],[4,1899496,55329596,6344952,8811504,8811904,5667200,1006656,8166720,2824592,31721076,10165020,56571876,(-1334393),289528,37708388,1546196,944520]⟩,⟨[fr131,fr31,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr9,fr126,fr39,fr89,fr134,fr141,fr142,fr18],[4,1899496,1546196,55329596,6344952,8811504,8811904,5667200,1006656,8166720,2824592,31721076,(-1334393),289528,37708388,56571876,(-10165020),944520]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr131,fr31,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr9,fr126,fr39,fr89,fr134,fr143,fr144,fr18],[4,1899496,1546196,55329596,6344952,8811504,8811904,5667200,1006656,8166720,2824592,31721076,(-1334393),289528,37708388,(-53183536),3388340,944520]⟩,⟨[fr131,fr31,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr9,fr126,fr39,fr89,fr134,fr145,fr146,fr18],[4,1899496,1546196,55329596,6344952,8811504,8811904,5667200,1006656,8166720,2824592,31721076,(-1334393),289528,37708388,46406856,10165020,944520]⟩,⟨[fr131,fr32,fr47,fr2,fr24,fr25,fr5,fr6,fr7,fr8,fr126,fr132,fr133,fr153,fr154,fr13,fr18,fr134],[4,1546196,55329596,9169544,2824592,8811504,8811904,5667200,1006656,8166720,28896484,10165020,56571876,2202977,289528,1899496,944520,37708388]⟩,⟨[fr131,fr1,fr32,fr3,fr25,fr5,fr6,fr7,fr8,fr155,fr156,fr153,fr154,fr13,fr18,fr157,fr84,fr158],[4,10165020,1546196,21143188,22027570,17622828,5667200,1006656,8166720,4405142,50924454,6608279,289528,1899496,944520,29009920,28896484,44053340]⟩,⟨[fr131,fr1,fr32,fr47,fr2,fr33,fr6,fr7,fr8,fr156,fr153,fr154,fr13,fr18,fr60,fr157,fr84,fr159],[4,10165020,1546196,26433112,70488652,400,5667200,1006656,8166720,28896484,1,289528,1899496,944520,66968692,29009920,28896484,26435712]⟩,⟨[fr131,fr1,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr153,fr154,fr13,fr18,fr82,fr84,fr157,fr170],[4,10165020,1546196,17621208,44053340,8811504,8811904,5667200,1006656,8166720,2202977,289528,1899496,944520,31721076,28896484,29009920,37708388]⟩,⟨[fr131,fr1,fr47,fr2,fr5,fr6,fr7,fr8,fr9,fr126,fr177,fr178,fr157,fr183,fr185,fr207,fr186,fr216],[1,2541255,4405302,11013335,100,1416800,251664,2041680,706148,7930269,(-5740145),2202876,7252480,474874,386549,72382,236130,9427097]⟩,⟨[fr131,fr1,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr220,fr177,fr157,fr187,fr188,fr207,fr189,fr109,fr95],[1,2541255,9690939,6608178,6608278,1416800,251664,2041680,6608278,13832399,(-5739695),7252480,474874,386549,72382,236130,13215906,16034970]⟩,⟨[fr131,fr1,fr47,fr5,fr6,fr7,fr8,fr50,fr177,fr178,fr157,fr187,fr188,fr207,fr189,fr60,fr84,fr221],[1,2541255,4405302,100,1416800,251664,2041680,9427097,(-5740145),2202876,7252480,474874,386549,72382,236130,7930269,7224121,11013335]⟩,⟨[fr131,fr1,fr47,fr33,fr6,fr7,fr115,fr177,fr157,fr187,fr188,fr207,fr189,fr60,fr109,fr116,fr160,fr222],[1,2541255,13832399,100,1416800,251664,10398042,868583,7252480,474874,386549,72382,236130,16742173,3789114,3173921,2041680,7224121]⟩,⟨[fr131,fr1,fr47,fr2,fr33,fr6,fr7,fr50,fr51,fr220,fr177,fr157,fr187,fr188,fr207,fr189,fr60,fr111],[1,2541255,6608278,14481402,100,1416800,251664,4083360,2041680,3140761,868583,7252480,474874,386549,72382,236130,16742173,6608928]⟩,⟨[fr131,fr1,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr177,fr157,fr187,fr188,fr207,fr189,fr82,fr84,fr224],[1,2541255,4405302,11013335,2202876,2202976,1416800,251664,2041680,(-1334393),7252480,474874,386549,72382,236130,7930269,7224121,9427097]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr3,fr24,fr63,fr33,fr6,fr34,fr45,fr10,fr11,fr39,fr40,fr41,fr42],[4,12197372,1864004,1234164,17874310,82328430,6124370,9861550,201648,6516808,483486,3081496,7747026,62179388,(-11701089),254088,1086120,519602]⟩,⟨[fr297,fr1,fr31,fr32,fr3,fr33,fr6,fr9,fr37,fr10,fr11,fr298,fr38,fr39,fr40,fr41,fr46,fr42],[4,12197372,1864004,1234164,26737038,201648,6516808,15068820,9992258,19903680,21833842,5015440,34182554,(-12345737),254088,1086120,161162,519602]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr46,fr49],[3,9148029,1398003,925623,4976402,19966878,151236,4887606,30185817,7014627,7404600,20192178,14927760,(-15148142),190566,814590,250772,33947397]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr2,fr3,fr63,fr33,fr6,fr48,fr51,fr11,fr39,fr40,fr41,fr52,fr53],[4,12197372,1864004,1234164,2668196,9730480,33827008,9872800,201648,6516808,5015440,14967280,55294076,(-10553537),254088,1086120,5614444,501544]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr3,fr33,fr6,fr48,fr8,fr9,fr10,fr11,fr39,fr40,fr41,fr54],[4,12197372,1864004,1234164,7520764,19761360,23479968,201648,6516808,15046320,9352836,29934560,29934560,15170556,(-10553537),254088,1086120,501544]⟩,⟨[fr297,fr1,fr31,fr32,fr2,fr3,fr44,fr33,fr6,fr50,fr51,fr11,fr39,fr40,fr41,fr52,fr55,fr56],[4,12197372,1864004,1234164,9725688,13774832,4792,201648,6516808,12373332,14967280,40252548,(-10553537),254088,1086120,5614444,7520764,501544]⟩,⟨[fr297,fr1,fr31,fr32,fr33,fr6,fr48,fr50,fr51,fr39,fr40,fr41,fr52,fr57,fr58,fr59,fr60,fr61],[122,372019846,56852122,37642002,6150264,198762644,1420861680,1592770945,456502040,(-420770284),7749684,33126660,171240542,17760771,297002462,4927358,2035273052,1034982285]⟩,⟨[fr297,fr1,fr31,fr32,fr33,fr6,fr48,fr51,fr37,fr39,fr40,fr41,fr52,fr57,fr58,fr59,fr60,fr62],[254,774533122,118364254,78369414,12804648,413817308,5047067360,950422280,3185541890,(-1528804913),16134588,68968620,356517194,63088342,2185009334,62480596,1051829874,639077720]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr57,fr72],[2,6098686,932002,617082,2899648,18388810,100824,3258404,20061760,4676418,4936400,13461452,9951840,(-5888169),127044,543060,250772,2445602]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr8,fr9,fr37,fr10,fr39,fr40,fr41,fr46,fr57,fr75],[54,164664522,25164054,16661214,88321376,917794830,2722248,87976908,126263286,133282800,363459204,268699680,11544397,3430188,14662620,4012352,752316,535821546]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr11,fr39,fr40,fr41,fr76],[4,12197372,1864004,1234164,10938972,26374032,201648,6516808,35108080,9352836,9872800,16643552,19903680,5139676,(-10553537),254088,1086120,501544]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr3,fr24,fr63,fr33,fr6,fr34,fr45,fr10,fr11,fr80,fr81,fr42,fr18],[4,12197372,1864004,1234164,17874310,82328430,6124370,9861550,201648,6516808,483486,3081496,7747026,62179388,(-11701089),254088,519602,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr33,fr6,fr48,fr50,fr51,fr78,fr37,fr80,fr81,fr52,fr49,fr60,fr18],[3,9148029,1398003,925623,14410856,151236,4887606,33947397,7404600,12730092,250772,19534744,(-15148142),190566,11733993,33947397,30512954,814590]⟩,⟨[fr297,fr1,fr31,fr32,fr2,fr33,fr6,fr8,fr78,fr80,fr81,fr49,fr82,fr83,fr84,fr85,fr86,fr18],[3,9148029,1398003,925623,14412653,151236,4887606,996099,250772,(-15148142),190566,33947397,50047698,33947397,25460184,41350200,75299394,814590]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr2,fr3,fr63,fr33,fr6,fr48,fr51,fr11,fr80,fr81,fr52,fr53,fr18],[4,12197372,1864004,1234164,2668196,9730480,33827008,9872800,201648,6516808,5015440,14967280,55294076,(-10553537),254088,5614444,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr3,fr33,fr6,fr48,fr8,fr9,fr10,fr11,fr80,fr81,fr54,fr18],[4,12197372,1864004,1234164,7520764,19761360,23479968,201648,6516808,15046320,9352836,29934560,29934560,15170556,(-10553537),254088,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr2,fr3,fr44,fr33,fr6,fr50,fr51,fr11,fr80,fr81,fr52,fr55,fr56,fr18],[4,12197372,1864004,1234164,9725688,13774832,4792,201648,6516808,12373332,14967280,40252548,(-10553537),254088,5614444,7520764,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr78,fr37,fr10,fr80,fr81,fr57,fr18],[300,914802900,139800300,92562300,379921155,2973534476,15123600,488760600,2715791760,642768252,564376656,2445602,2165953920,1419407940,(-779287265),19056600,33947397,81459000]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr11,fr80,fr81,fr76,fr18],[4,12197372,1864004,1234164,10938972,26374032,201648,6516808,35108080,9352836,9872800,16643552,19903680,5139676,(-10553537),254088,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr3,fr24,fr63,fr33,fr6,fr34,fr45,fr10,fr11,fr88,fr89,fr42,fr18],[4,12197372,1864004,1234164,17874310,82328430,6124370,9861550,201648,6516808,483486,3081496,7747026,62179388,11701089,254088,519602,1086120]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr297,fr1,fr31,fr32,fr47,fr33,fr6,fr48,fr50,fr51,fr78,fr37,fr88,fr89,fr52,fr49,fr60,fr18],[3,9148029,1398003,925623,14410856,151236,4887606,33947397,7404600,12730092,250772,19534744,15148142,190566,11733993,33947397,30512954,814590]⟩,⟨[fr297,fr1,fr31,fr32,fr2,fr33,fr6,fr8,fr78,fr88,fr89,fr49,fr82,fr83,fr84,fr85,fr86,fr18],[3,9148029,1398003,925623,14412653,151236,4887606,996099,250772,15148142,190566,33947397,50047698,33947397,25460184,41350200,75299394,814590]⟩,⟨[fr297,fr1,fr31,fr32,fr43,fr2,fr3,fr63,fr33,fr6,fr48,fr51,fr11,fr88,fr89,fr52,fr53,fr18],[4,12197372,1864004,1234164,2668196,9730480,33827008,9872800,201648,6516808,5015440,14967280,55294076,10553537,254088,5614444,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr3,fr33,fr6,fr48,fr8,fr9,fr10,fr11,fr88,fr89,fr54,fr18],[4,12197372,1864004,1234164,7520764,19761360,23479968,201648,6516808,15046320,9352836,29934560,29934560,15170556,10553537,254088,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr2,fr3,fr44,fr33,fr6,fr50,fr51,fr11,fr88,fr89,fr52,fr55,fr56,fr18],[4,12197372,1864004,1234164,9725688,13774832,4792,201648,6516808,12373332,14967280,40252548,10553537,254088,5614444,7520764,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr78,fr37,fr10,fr88,fr89,fr57,fr18],[300,914802900,139800300,92562300,379921155,2973534476,15123600,488760600,2715791760,642768252,564376656,2445602,2165953920,1419407940,779287265,19056600,33947397,81459000]⟩,⟨[fr297,fr1,fr31,fr32,fr47,fr2,fr33,fr6,fr48,fr8,fr9,fr37,fr10,fr11,fr88,fr89,fr76,fr18],[4,12197372,1864004,1234164,10938972,26374032,201648,6516808,35108080,9352836,9872800,16643552,19903680,5139676,10553537,254088,501544,1086120]⟩,⟨[fr297,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr34,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55],[4,12197372,1864004,54130512,3913600,11876820,12078468,6516808,9352836,1003088,17485351,254088,1234164,1086120,18416392,29934560,79010616,40006852]⟩,⟨[fr297,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55,fr54],[4,12197372,1864004,52625880,19963008,9870644,10072292,6516808,9352836,17485351,254088,1234164,1086120,26441096,29934560,95060024,40006852,501544]⟩,⟨[fr297,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55,fr57],[12,36592116,5592012,157877640,44842704,34627372,35232316,19550424,28058508,61233073,762264,3702492,3258360,59261528,89803680,310257272,94943356,1504632]⟩,⟨[fr297,fr1,fr31,fr47,fr2,fr25,fr5,fr6,fr8,fr112,fr98,fr100,fr41,fr60,fr84,fr113,fr55,fr76],[12,36592116,5592012,157877640,29796384,39642812,40247756,19550424,28058508,62486933,762264,3702492,3258360,39199768,89803680,305241832,99958796,1504632]⟩,⟨[fr297,fr1,fr31,fr47,fr2,fr33,fr6,fr7,fr115,fr112,fr98,fr100,fr41,fr101,fr60,fr116,fr117,fr42],[2,6098686,932002,16496535,7332764,100824,3258404,241743,28188778,1299004,127044,617082,543060,9771260,33365132,15819508,1299005,259801]⟩,⟨[fr300,fr31,fr32,fr2,fr24,fr25,fr5,fr6,fr7,fr51,fr126,fr132,fr133,fr213,fr129,fr134,fr135,fr18],[12,5592012,3702492,88823156,30906592,24596492,25201436,19550424,3009264,28058508,33686664,36592116,177391600,34791792,762264,115005116,6300365,3258360]⟩,⟨[fr300,fr31,fr2,fr25,fr5,fr6,fr7,fr8,fr51,fr126,fr132,fr133,fr213,fr39,fr89,fr134,fr14,fr18],[12,5592012,57916564,24596492,25201436,19550424,3009264,15453296,12605212,64593256,36592116,177391600,34791792,(-4013573),762264,115005116,3702492,3258360]⟩,⟨[fr300,fr31,fr32,fr2,fr24,fr25,fr5,fr6,fr7,fr51,fr126,fr213,fr39,fr89,fr134,fr141,fr142,fr18],[12,5592012,3702492,88823156,30906592,24596492,25201436,19550424,3009264,28058508,33686664,34791792,(-4013573),762264,115005116,177391600,(-36592116),3258360]⟩,⟨[fr300,fr31,fr32,fr2,fr24,fr25,fr5,fr6,fr7,fr51,fr126,fr213,fr39,fr89,fr134,fr143,fr144,fr18],[12,5592012,3702492,88823156,30906592,24596492,25201436,19550424,3009264,28058508,33686664,34791792,(-4013573),762264,115005116,(-165194228),12197372,3258360]⟩,⟨[fr300,fr31,fr32,fr2,fr24,fr25,fr5,fr6,fr7,fr51,fr126,fr213,fr39,fr89,fr134,fr145,fr146,fr18],[12,5592012,3702492,88823156,30906592,24596492,25201436,19550424,3009264,28058508,33686664,34791792,(-4013573),762264,115005116,140799484,36592116,3258360]⟩,⟨[fr300,fr32,fr2,fr24,fr25,fr5,fr6,fr7,fr51,fr126,fr132,fr133,fr213,fr153,fr154,fr13,fr18,fr134],[12,3702492,88823156,30906592,24596492,25201436,19550424,3009264,28058508,33686664,36592116,177391600,34791792,6300365,762264,5592012,3258360,115005116]⟩,⟨[fr300,fr1,fr3,fr5,fr6,fr7,fr51,fr126,fr213,fr177,fr178,fr157,fr183,fr185,fr207,fr186,fr216,fr301],[2,6098686,133985919,100824,3258404,501544,4676418,5614444,48960051,(-82856245),28093315,14868458,932002,617082,127044,543060,43161419,71981699]⟩,⟨[fr300,fr1,fr43,fr2,fr33,fr6,fr7,fr51,fr177,fr157,fr183,fr185,fr207,fr186,fr216,fr302,fr60,fr52],[1,3049343,10382956,17760771,50412,1629202,250772,3741820,762262,7434229,466001,308541,63522,271530,7483640,6300359,16682566,1403611]⟩,⟨[fr300,fr1,fr2,fr25,fr5,fr6,fr7,fr8,fr213,fr177,fr157,fr183,fr185,fr207,fr186,fr216,fr82,fr84],[3,9148029,71981699,6149123,6300359,4887606,752316,7014627,37449227,(-4013573),22302687,1398003,925623,190566,814590,28751279,(-12602965),22450920]⟩,⟨[fr300,fr1,fr43,fr2,fr4,fr33,fr6,fr7,fr51,fr303,fr177,fr178,fr239,fr157,fr187,fr188,fr207,fr189],[3,9148029,8697948,30170403,2423463,151236,4887606,752316,7014627,4210833,(-6920439),1453433,22116983,22302687,1398003,925623,190566,814590]⟩,⟨[fr300,fr1,fr31,fr3,fr25,fr5,fr6,fr7,fr8,fr213,fr157,fr270,fr14,fr271,fr182,fr307,fr84,fr309],[12,36592116,5592012,165968984,82237052,82841996,19550424,3009264,28058508,34791792,89210748,(-18423713),3702492,762264,3258360,172645676,89803680,172921680]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr31,fr32,fr3,fr33,fr6,fr34,fr9,fr35,fr36,fr37,fr10,fr11,fr38,fr39,fr40,fr41,fr42],[12,30495060,5698488,4638588,93304960,1200,17001600,1658848,32585068,8464448,8464448,20838844,52831660,83854436,97026076,(-34149931),868584,2833560,1361120]⟩,⟨[fr0,fr1,fr31,fr32,fr3,fr33,fr6,fr34,fr9,fr35,fr36,fr37,fr10,fr11,fr38,fr80,fr81,fr42,fr18],[12,30495060,5698488,4638588,93304960,1200,17001600,1658848,32585068,8464448,8464448,20838844,52831660,83854436,97026076,(-34149931),868584,1361120,2833560]⟩,⟨[fr0,fr1,fr31,fr32,fr3,fr33,fr6,fr34,fr9,fr35,fr36,fr37,fr10,fr11,fr38,fr88,fr89,fr42,fr18],[12,30495060,5698488,4638588,93304960,1200,17001600,1658848,32585068,8464448,8464448,20838844,52831660,83854436,97026076,34149931,868584,1361120,2833560]⟩,⟨[fr0,fr1,fr31,fr103,fr5,fr6,fr7,fr8,fr105,fr37,fr98,fr100,fr41,fr101,fr60,fr84,fr49,fr106,fr107],[1,2541255,474874,24230292,100,1416800,251664,2041680,17621563,6608329,72382,386549,236130,7224120,10133444,7224121,17621563,17621563,35243227]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr24,fr33,fr6,fr7,fr8,fr34,fr126,fr45,fr115,fr127,fr128,fr129,fr130,fr124],[4,1899496,1546196,55329595,79664351,64507934,400,5667200,1006655,8166720,1,2460757,1,26435724,10165020,38948060,289528,28896480,944520]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr45,fr127,fr128,fr137,fr129,fr138,fr124],[20,9497480,7730980,276647980,107141536,105353336,81765908,81767908,28336000,5033280,40833600,194893072,113125164,50825100,132025828,7839309,1447640,113125164,4722600]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr45,fr127,fr128,fr137,fr129,fr138,fr18],[20,9497480,7730980,276647980,107141536,105353336,81765908,81767908,28336000,5033280,40833600,194893072,113125164,50825100,132025828,7839309,1447640,113125164,4722600]⟩,⟨[fr125,fr31,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr127,fr128,fr39,fr89,fr138,fr14,fr18],[60,28492440,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,152475300,396077484,36546687,4342920,339375492,23192940,14167800]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr39,fr89,fr138,fr147,fr148,fr18],[60,28492440,23192940,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,36546687,4342920,339375492,396077484,(-152475300),14167800]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr39,fr89,fr138,fr149,fr150,fr18],[60,28492440,23192940,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,36546687,4342920,339375492,(-345252384),50825100,14167800]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr39,fr89,fr138,fr151,fr146,fr18],[60,28492440,23192940,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,36546687,4342920,339375492,243602184,152475300,14167800]⟩,⟨[fr125,fr1,fr32,fr47,fr2,fr25,fr6,fr7,fr77,fr128,fr155,fr153,fr154,fr13,fr18,fr138,fr60,fr160,fr117],[28,71155140,10823372,305539264,166351732,81765108,39670400,7046592,202275388,80973856,81767908,5378549,2026696,13296472,6611640,142021648,141709212,57167040,142021648]⟩,⟨[fr125,fr32,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr154,fr80,fr13,fr18,fr138,fr161,fr148],[60,23192940,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,4342920,23517927,28492440,14167800,339375492,(-396077484),(-152475300)]⟩,⟨[fr125,fr32,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr154,fr80,fr13,fr18,fr138,fr149,fr150],[60,23192940,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,4342920,23517927,28492440,14167800,339375492,(-345252384),50825100]⟩,⟨[fr125,fr32,fr47,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr51,fr45,fr154,fr80,fr13,fr18,fr138,fr151,fr146],[60,23192940,829943940,321424608,39499736,276560272,245297724,245303724,85008000,15099840,122500800,62815220,4342920,23517927,28492440,14167800,339375492,243602184,152475300]⟩,⟨[fr125,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr154,fr80,fr13,fr18,fr138,fr82,fr83,fr84,fr161,fr148],[20,7730980,276647980,107141536,81765908,81767908,28336000,5033280,40833600,1447640,7839309,9497480,4722600,113125164,7771828,(-113125164),144482420,(-132025828),(-50825100)]⟩,⟨[fr125,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr154,fr80,fr13,fr18,fr138,fr82,fr83,fr84,fr149,fr150],[20,7730980,276647980,107141536,81765908,81767908,28336000,5033280,40833600,1447640,7839309,9497480,4722600,113125164,7771828,(-113125164),144482420,(-115084128),16941700]⟩,⟨[fr125,fr32,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr154,fr80,fr13,fr18,fr138,fr82,fr83,fr84,fr151,fr146],[20,7730980,276647980,107141536,81765908,81767908,28336000,5033280,40833600,1447640,7839309,9497480,4722600,113125164,7771828,(-113125164),144482420,81200728,50825100]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr24,fr33,fr6,fr8,fr34,fr126,fr45,fr127,fr171,fr156,fr172,fr154,fr88,fr18],[4,1899496,1546196,48297980,79367836,40085520,400,5667200,8166720,1006656,25876516,1006656,10165020,18844900,6024960,38515584,289528,8622241,944520]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr33,fr6,fr8,fr34,fr9,fr126,fr45,fr127,fr171,fr156,fr172,fr174,fr40,fr18],[4,1899496,1546196,48297980,39282316,400,5667200,8166720,1006656,40085520,65962036,1006656,10165020,18844900,6024960,38515584,7753657,289528,944520]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr33,fr6,fr8,fr34,fr9,fr126,fr45,fr127,fr171,fr156,fr172,fr176,fr89,fr18],[4,1899496,1546196,48297980,39282316,400,5667200,8166720,1006656,40085520,65962036,1006656,10165020,18844900,6024960,38515584,7753657,289528,944520]⟩,⟨[fr131,fr1,fr47,fr2,fr5,fr6,fr7,fr8,fr9,fr126,fr133,fr177,fr178,fr13,fr100,fr190,fr179,fr191,fr182],[2,5082510,27664798,3172476,200,2833600,503328,4083360,1412296,15860538,23203428,(-11480290),4405752,949748,773098,9427097,144764,9427097,472260]⟩,⟨[fr131,fr1,fr47,fr2,fr5,fr6,fr7,fr8,fr9,fr126,fr133,fr177,fr178,fr13,fr100,fr179,fr191,fr190,fr182],[2,5082510,27664798,3172476,200,2833600,503328,4083360,1412296,15860538,23203428,(-11480290),4405752,949748,773098,144764,9427097,9427097,472260]⟩,⟨[fr131,fr1,fr47,fr2,fr5,fr6,fr7,fr8,fr9,fr126,fr133,fr177,fr178,fr205,fr183,fr14,fr203,fr191,fr184],[2,5082510,27664798,3172476,200,2833600,503328,4083360,1412296,15860538,23203428,(-11480290),4405752,9427097,949748,773098,144764,9427097,472260]⟩,⟨[fr131,fr1,fr47,fr2,fr5,fr6,fr7,fr8,fr9,fr126,fr133,fr177,fr178,fr183,fr14,fr203,fr191,fr205,fr184],[2,5082510,27664798,3172476,200,2833600,503328,4083360,1412296,15860538,23203428,(-11480290),4405752,949748,773098,144764,9427097,9427097,472260]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr131,fr1,fr47,fr5,fr6,fr7,fr51,fr126,fr213,fr177,fr178,fr157,fr183,fr185,fr207,fr191,fr214,fr186,fr215],[2,5082510,49995306,200,2833600,503328,4083360,6281522,9579016,(-11480290),4405752,14504960,949748,773098,144764,15802843,15802843,472260,12751492]⟩,⟨[fr131,fr1,fr47,fr2,fr33,fr6,fr7,fr77,fr51,fr177,fr178,fr157,fr187,fr188,fr207,fr191,fr189,fr60,fr214],[2,5082510,27664798,3172276,200,2833600,503328,6281522,4083360,(-11480690),4405952,14504960,949748,773098,144764,9427097,472260,15860538,9427097]⟩,⟨[fr131,fr1,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr177,fr157,fr187,fr188,fr207,fr191,fr189,fr82,fr84,fr214],[2,5082510,27664798,3172476,4405752,4405952,2833600,503328,4083360,(-2668786),14504960,949748,773098,144764,9427097,472260,15860538,14448242,9427097]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr2,fr3,fr44,fr25,fr6,fr7,fr51,fr45,fr128,fr264,fr265,fr266,fr267,fr184],[60,152475300,28492440,23192940,584640216,76120884,39499736,31256548,490601448,85008000,15099840,122500800,62815220,243602184,245303724,(-339375492),36546687,4342920,14167800]⟩,⟨[fr125,fr1,fr47,fr2,fr3,fr44,fr25,fr6,fr7,fr51,fr45,fr128,fr264,fr265,fr268,fr13,fr100,fr269,fr186],[60,152475300,584640216,76120884,39499736,31256548,490601448,85008000,15099840,122500800,62815220,243602184,245303724,(-339375492),36546687,28492440,23192940,4342920,14167800]⟩,⟨[fr125,fr1,fr31,fr47,fr3,fr25,fr6,fr7,fr9,fr51,fr45,fr128,fr264,fr265,fr270,fr14,fr271,fr182,fr272],[8,20330040,3798992,88101480,24658348,70488252,11334400,2013312,27726796,16333440,17617628,47704468,35244526,(-52862154),6141573,3092392,579056,1889040,12686814]⟩,⟨[fr125,fr1,fr31,fr47,fr2,fr25,fr6,fr7,fr9,fr51,fr126,fr264,fr265,fr219,fr270,fr14,fr271,fr182,fr273],[4,10165020,1899496,26433112,17617628,26435312,5667200,1006656,1534224,8166720,14097268,13217856,(-13217856),2574208,868583,1546196,289528,944520,15678628]⟩,⟨[fr125,fr1,fr32,fr47,fr33,fr6,fr34,fr126,fr45,fr213,fr274,fr265,fr275,fr219,fr276,fr13,fr40,fr42,fr18],[108,274455540,41747292,1221122100,10800,153014400,14929632,166937880,163588796,274958360,471555320,1327257196,300667412,1551560952,(-307349379),51286392,7817256,12250080,25502040]⟩,⟨[fr125,fr1,fr32,fr3,fr24,fr33,fr6,fr51,fr213,fr265,fr219,fr276,fr13,fr40,fr52,fr277,fr278,fr18,fr279],[4,10165020,1546196,634985740,338601400,400,5667200,14448242,223792156,223789556,476589032,(-89969025),1899496,289528,6281522,139560876,8422868,944520,15839080]⟩,⟨[fr125,fr1,fr32,fr44,fr6,fr51,fr274,fr265,fr219,fr276,fr13,fr40,fr52,fr277,fr278,fr18,fr60,fr280,fr95],[36,91485180,13915764,199772932,51004800,130034178,37813268,189042940,487922088,(-96962625),17095464,2605752,56533698,230076548,4529952,8500680,372641680,3600,129449416]⟩,⟨[fr125,fr1,fr32,fr47,fr3,fr44,fr6,fr51,fr265,fr275,fr219,fr276,fr13,fr40,fr52,fr18,fr281,fr280,fr221],[12,30495060,4638588,165988788,126165556,2460772,17001600,43344726,(-2460772),81767908,82108216,(-17221035),5698488,868584,18844566,2833560,3019968,1200,129699248]⟩,⟨[fr125,fr1,fr32,fr47,fr3,fr44,fr33,fr6,fr51,fr265,fr275,fr219,fr276,fr13,fr40,fr52,fr18,fr281,fr282],[12,30495060,4638588,165988788,126165556,2460772,129699248,17001600,43344726,(-2460772),81767908,82108216,(-17221035),5698488,868584,18844566,2833560,3019968,129698048]⟩,⟨[fr125,fr1,fr32,fr47,fr2,fr33,fr6,fr8,fr265,fr275,fr219,fr276,fr13,fr40,fr278,fr18,fr82,fr83,fr84],[12,30495060,4638588,165988788,46145600,1200,17001600,24500160,37805468,101901028,162640696,(-32320875),5698488,868584,1509984,2833560,(-206698036),22705628,86689452]⟩,⟨[fr125,fr1,fr32,fr47,fr2,fr33,fr6,fr51,fr274,fr265,fr219,fr276,fr13,fr40,fr52,fr288,fr60,fr18,fr289],[4,10165020,1546196,54906492,7813324,400,5667200,14448242,20556224,56635392,60055808,(-10773625),1899496,289528,6281522,503328,77035252,944520,8763364]⟩,⟨[fr125,fr1,fr32,fr47,fr3,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr276,fr13,fr40,fr52,fr293,fr294,fr18],[12,30495060,4638588,79576948,9432216,1200,17001600,43344726,210338292,119461640,316994988,243173176,(-47420715),5698488,868584,18844566,56489772,3019968,2833560]⟩,⟨[fr125,fr1,fr32,fr3,fr24,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr276,fr13,fr40,fr52,fr293,fr294,fr18],[12,30495060,4638588,9432216,79576948,1200,17001600,43344726,130761344,119461640,316994988,243173176,(-47420715),5698488,868584,18844566,56489772,3019968,2833560]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr33,fr6,fr34,fr126,fr45,fr213,fr274,fr265,fr275,fr219,fr176,fr81,fr42,fr18],[108,274455540,51286392,41747292,1221122100,10800,153014400,14929632,166937880,163588796,274958360,471555320,1327257196,300667412,1551560952,307349379,7817256,12250080,25502040]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr3,fr44,fr33,fr6,fr51,fr265,fr275,fr219,fr176,fr81,fr52,fr277,fr278,fr18],[12,30495060,5698488,4638588,73697588,68261236,23439972,1200,17001600,43344726,37805468,55755428,162640696,32320875,868584,18844566,46145600,1509984,2833560]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr2,fr44,fr33,fr6,fr51,fr274,fr265,fr219,fr176,fr81,fr52,fr288,fr60,fr18],[12,30495060,5698488,4638588,160337794,10294926,13145046,1200,17001600,43344726,66050354,169906176,162640696,32320875,868584,18844566,1509984,231105756,2833560]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr3,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr176,fr81,fr52,fr293,fr294,fr18],[12,30495060,5698488,4638588,79576948,9432216,1200,17001600,43344726,210338292,119461640,316994988,243173176,47420715,868584,18844566,56489772,3019968,2833560]⟩,⟨[fr125,fr1,fr31,fr32,fr3,fr24,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr176,fr81,fr52,fr293,fr294,fr18],[12,30495060,5698488,4638588,9432216,79576948,1200,17001600,43344726,130761344,119461640,316994988,243173176,47420715,868584,18844566,56489772,3019968,2833560]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr33,fr6,fr34,fr126,fr45,fr213,fr274,fr265,fr275,fr219,fr89,fr296,fr42,fr18],[108,274455540,51286392,41747292,1221122100,10800,153014400,14929632,166937880,163588796,274958360,471555320,1327257196,300667412,1551560952,7817256,307349379,12250080,25502040]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr3,fr44,fr33,fr6,fr51,fr265,fr275,fr219,fr89,fr296,fr52,fr277,fr278,fr18],[12,30495060,5698488,4638588,73697588,68261236,23439972,1200,17001600,43344726,37805468,55755428,162640696,868584,32320875,18844566,46145600,1509984,2833560]⟩]
private theorem frk14:FQ.allOk 18 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr125,fr1,fr31,fr32,fr47,fr2,fr44,fr33,fr6,fr51,fr274,fr265,fr219,fr89,fr296,fr52,fr288,fr60,fr18],[12,30495060,5698488,4638588,160337794,10294926,13145046,1200,17001600,43344726,66050354,169906176,162640696,868584,32320875,18844566,1509984,231105756,2833560]⟩,⟨[fr125,fr1,fr31,fr32,fr47,fr3,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr89,fr296,fr52,fr293,fr294,fr18],[12,30495060,5698488,4638588,79576948,9432216,1200,17001600,43344726,210338292,119461640,316994988,243173176,868584,47420715,18844566,56489772,3019968,2833560]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr25,fr6,fr7,fr9,fr51,fr45,fr274,fr264,fr265,fr275,fr161,fr148,fr269,fr41],[14,6648236,5411686,145427588,49513238,80363430,19835200,3523296,28955212,28583520,24308622,8043583,40182415,(-40360288),12338035,(-46937758),(-35577570),1013348,3305820]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr25,fr6,fr7,fr9,fr51,fr45,fr274,fr264,fr265,fr275,fr149,fr150,fr269,fr41],[14,6648236,5411686,145427588,49513238,80363430,19835200,3523296,28955212,28583520,24308622,8043583,40182415,(-40360288),12338035,(-35078568),11859190,1013348,3305820]⟩,⟨[fr125,fr31,fr32,fr47,fr2,fr25,fr6,fr7,fr9,fr51,fr45,fr274,fr264,fr265,fr275,fr151,fr146,fr269,fr41],[14,6648236,5411686,145427588,49513238,80363430,19835200,3523296,28955212,28583520,24308622,8043583,40182415,(-40360288),12338035,11360188,35577570,1013348,3305820]⟩,⟨[fr297,fr1,fr31,fr103,fr5,fr6,fr7,fr8,fr105,fr37,fr98,fr100,fr41,fr101,fr60,fr84,fr49,fr106,fr107],[1,3049343,466001,23959709,50412,1629202,250772,2338209,17760172,6299762,63522,308541,271530,7483638,10181156,7483640,17760172,17760172,35570758]⟩,⟨[fr299,fr31,fr32,fr2,fr24,fr33,fr6,fr7,fr8,fr34,fr51,fr45,fr115,fr127,fr128,fr213,fr129,fr130,fr124],[4,1864004,1234164,82637272,55132996,201648,6516808,1003086,6986289,2,2366547,2,25201460,12197372,42329560,11597266,254088,29934552,1086120]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr45,fr127,fr128,fr137,fr129,fr138,fr124],[20,9320020,6170820,57986320,115211364,102703524,79329192,80337432,32584040,5015440,46764180,195342548,115005116,60986860,142312512,8666911,1270440,115005116,5430600]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr45,fr127,fr128,fr137,fr129,fr138,fr18],[20,9320020,6170820,57986320,115211364,102703524,79329192,80337432,32584040,5015440,46764180,195342548,115005116,60986860,142312512,8666911,1270440,115005116,5430600]⟩,⟨[fr299,fr31,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr127,fr128,fr39,fr89,fr138,fr14,fr18],[60,27960060,173958960,345634092,112768024,195342548,237987576,241012296,97752120,15046320,140292540,149672800,182960580,426937536,37434693,3811320,345015348,18512460,16291800]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr39,fr89,fr138,fr147,fr148,fr18],[60,27960060,18512460,173958960,345634092,112768024,195342548,237987576,241012296,97752120,15046320,140292540,149672800,37434693,3811320,345015348,426937536,(-182960580),16291800]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr39,fr89,fr138,fr149,fr150,fr18],[60,27960060,18512460,173958960,345634092,112768024,195342548,237987576,241012296,97752120,15046320,140292540,149672800,37434693,3811320,345015348,(-365950676),60986860,16291800]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr39,fr89,fr138,fr151,fr146,fr18],[60,27960060,18512460,173958960,345634092,112768024,195342548,237987576,241012296,97752120,15046320,140292540,149672800,37434693,3811320,345015348,243976956,182960580,16291800]⟩,⟨[fr299,fr32,fr2,fr25,fr5,fr6,fr7,fr51,fr45,fr127,fr128,fr213,fr171,fr156,fr153,fr154,fr13,fr18,fr138],[36,11107476,600255928,85018364,86833196,58651272,9027792,84175524,33686664,109776348,83210788,219552928,173693356,115177552,13286651,2286792,16776036,9775080,33686664]⟩,⟨[fr299,fr31,fr32,fr2,fr24,fr33,fr6,fr34,fr51,fr126,fr45,fr127,fr213,fr171,fr156,fr172,fr154,fr88,fr18],[4,1864004,1234164,97454908,36524536,201648,6516808,1003088,9352836,8219624,1003088,12197372,20983016,17539544,8382664,37238492,254088,8306537,1086120]⟩,⟨[fr299,fr31,fr32,fr2,fr24,fr33,fr6,fr34,fr51,fr126,fr45,fr127,fr213,fr171,fr156,fr172,fr174,fr40,fr18],[4,1864004,1234164,97454908,36524536,201648,6516808,1003088,9352836,8219624,1003088,12197372,20983016,17539544,8382664,37238492,7544273,254088,1086120]⟩,⟨[fr299,fr31,fr32,fr2,fr24,fr33,fr6,fr34,fr51,fr126,fr45,fr127,fr213,fr171,fr156,fr172,fr176,fr89,fr18],[4,1864004,1234164,97454908,36524536,201648,6516808,1003088,9352836,8219624,1003088,12197372,20983016,17539544,8382664,37238492,7544273,254088,1086120]⟩,⟨[fr300,fr1,fr2,fr33,fr6,fr7,fr8,fr51,fr126,fr133,fr213,fr177,fr178,fr13,fr100,fr190,fr179,fr191,fr182],[6,18296058,28655810,302472,9775212,1504632,7726648,6302606,32296628,70399742,17395896,(-33228582),12600718,2796006,1851246,28751279,381132,28751279,1629180]⟩,⟨[fr300,fr1,fr2,fr33,fr6,fr7,fr8,fr51,fr126,fr133,fr213,fr177,fr178,fr13,fr100,fr179,fr191,fr190,fr182],[6,18296058,28655810,302472,9775212,1504632,7726648,6302606,32296628,70399742,17395896,(-33228582),12600718,2796006,1851246,381132,28751279,28751279,1629180]⟩,⟨[fr300,fr1,fr2,fr33,fr6,fr7,fr8,fr51,fr126,fr133,fr213,fr177,fr178,fr205,fr183,fr14,fr203,fr191,fr184],[6,18296058,28655810,302472,9775212,1504632,7726648,6302606,32296628,70399742,17395896,(-33228582),12600718,28751279,2796006,1851246,381132,28751279,1629180]⟩,⟨[fr300,fr1,fr2,fr33,fr6,fr7,fr8,fr51,fr126,fr133,fr213,fr177,fr178,fr183,fr14,fr203,fr191,fr205,fr184],[6,18296058,28655810,302472,9775212,1504632,7726648,6302606,32296628,70399742,17395896,(-33228582),12600718,2796006,1851246,381132,28751279,28751279,1629180]⟩]
private theorem frk15:FQ.allOk 18 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr300,fr1,fr47,fr5,fr6,fr7,fr51,fr126,fr213,fr177,fr178,fr157,fr183,fr185,fr207,fr191,fr214,fr186,fr215],[3,9148029,29932437,151236,4887606,752316,7014627,8421666,16424596,(-16311819),6149123,22302687,1398003,925623,190566,25478534,25478534,814590,22205789]⟩,⟨[fr299,fr1,fr43,fr2,fr33,fr6,fr7,fr77,fr45,fr177,fr219,fr183,fr185,fr207,fr186,fr216,fr302,fr60,fr42],[2,6098686,16868897,35521542,100824,3258404,241743,8472255,1299005,6720544,14868458,932002,617082,127044,543060,9771260,28188778,32066127,259801]⟩,⟨[fr299,fr1,fr32,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr128,fr213,fr304,fr265,fr80,fr13,fr305,fr18],[12,36592116,3702492,195903544,56388278,82237052,82841996,19550424,3009264,28058508,29934560,83434928,34791792,86598842,(-86322838),24806707,5592012,762264,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr128,fr265,fr266,fr267,fr184],[60,182960580,27960060,18512460,173958960,345634092,112768024,195342548,237987576,241012296,97752120,15046320,140292540,149672800,243976956,(-345015348),37434693,3811320,16291800]⟩,⟨[fr299,fr1,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr128,fr265,fr268,fr13,fr100,fr269,fr186],[60,182960580,173958960,345634092,112768024,195342548,237987576,241012296,97752120,15046320,140292540,149672800,243976956,(-345015348),37434693,27960060,18512460,3811320,16291800]⟩,⟨[fr299,fr1,fr31,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr45,fr128,fr213,fr265,fr270,fr14,fr271,fr182,fr306],[12,36592116,5592012,338890664,82237052,82841996,19550424,3009264,28058508,428961360,172921680,256632612,34791792,(-172921680),24806707,3702492,762264,3258360,173197684]⟩,⟨[fr299,fr1,fr31,fr43,fr2,fr33,fr6,fr7,fr8,fr265,fr219,fr270,fr14,fr271,fr182,fr307,fr60,fr84,fr308],[4,12197372,1864004,11597264,71043084,201648,6516808,1003088,9352836,25201436,80139788,(-5538097),1234164,254088,1086120,80337432,66730264,29934560,25201436]⟩,⟨[fr299,fr1,fr31,fr43,fr2,fr33,fr6,fr7,fr8,fr128,fr265,fr270,fr14,fr271,fr182,fr60,fr84,fr310,fr311],[2,6098686,932002,5798632,35521542,100824,3258404,501544,4676418,98822,(-7483640),2252041,617082,127044,543060,33365132,14967280,7483640,20084358]⟩,⟨[fr299,fr1,fr31,fr43,fr2,fr25,fr5,fr6,fr7,fr77,fr128,fr265,fr270,fr14,fr271,fr182,fr60,fr160,fr117],[20,60986860,9320020,57986320,115211364,79329192,80337432,32584040,5015440,149672800,81325652,(-115005116),12478231,6170820,1270440,5430600,12301592,46764180,115005116]⟩,⟨[fr299,fr1,fr31,fr2,fr25,fr5,fr6,fr7,fr8,fr128,fr213,fr265,fr270,fr14,fr271,fr182,fr82,fr83,fr84],[20,60986860,9320020,173197684,79329192,80337432,32584040,5015440,46764180,81325652,57986320,(-115005116),12478231,6170820,1270440,5430600,(-45684728),(-115005116),149672800]⟩,⟨[fr299,fr1,fr32,fr43,fr2,fr33,fr6,fr34,fr45,fr213,fr274,fr265,fr275,fr219,fr276,fr13,fr40,fr42,fr18],[12,36592116,3702492,15999388,54234594,604944,19550424,1450458,24738540,88101756,60064864,164700540,21837624,178352372,(-35103267),5592012,762264,1558806,3258360]⟩,⟨[fr299,fr1,fr32,fr3,fr44,fr33,fr6,fr51,fr265,fr275,fr219,fr276,fr13,fr40,fr52,fr277,fr278,fr18,fr312],[20,60986860,6170820,400345636,48652400,1008240,32584040,74836400,14363052,174014676,177410684,(-52767685),9320020,1270440,28072220,37938252,2507720,5430600,133862824]⟩,⟨[fr299,fr1,fr32,fr33,fr6,fr51,fr213,fr265,fr219,fr276,fr13,fr40,fr52,fr313,fr278,fr18,fr314,fr60,fr315],[124,378118532,38259084,6251088,202021048,463985680,161737464,1797808608,4517461612,(-734555547),57784124,7876728,174047764,1234934068,56287454,33669720,1037156348,1906900720,81479180]⟩,⟨[fr299,fr1,fr32,fr43,fr2,fr33,fr6,fr51,fr265,fr219,fr276,fr13,fr40,fr52,fr313,fr18,fr314,fr60,fr316],[4,12197372,1234164,41531824,71043084,201648,6516808,14967280,12600718,54938352,(-5538097),1864004,254088,5614444,12600718,1086120,42535278,66730264,1003088]⟩,⟨[fr299,fr1,fr32,fr2,fr33,fr6,fr8,fr213,fr265,fr219,fr276,fr13,fr40,fr278,fr18,fr314,fr82,fr83,fr84],[4,12197372,1234164,161974692,201648,6516808,9352836,111996456,45263196,120263308,(-10553537),1864004,254088,501544,1086120,100399192,(-45266192),40247756,29934560]⟩,⟨[fr299,fr1,fr32,fr2,fr33,fr6,fr51,fr274,fr265,fr219,fr276,fr13,fr40,fr52,fr318,fr288,fr18,fr60,fr314],[4,12197372,1234164,24071464,201648,6516808,14967280,20103172,55294076,59912380,(-10553537),1864004,254088,5614444,7170492,501544,1086120,83931636,9872800]⟩,⟨[fr299,fr1,fr32,fr43,fr3,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr276,fr13,fr40,fr52,fr293,fr294,fr18],[12,36592116,3702492,124450828,10410408,604944,19550424,44901840,210601200,120178636,315871188,240238580,(-46706931),5592012,762264,16843332,59711040,3009264,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr2,fr33,fr6,fr34,fr45,fr213,fr274,fr265,fr275,fr219,fr176,fr81,fr42,fr18],[12,36592116,5592012,3702492,15999388,54234594,604944,19550424,1450458,24738540,88101756,60064864,164700540,21837624,178352372,35103267,762264,1558806,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr51,fr265,fr275,fr219,fr176,fr81,fr52,fr313,fr278,fr18],[12,36592116,5592012,3702492,14447716,69879592,120029672,604944,19550424,44901840,35390396,80055116,159991540,31660611,762264,16843332,20344076,1504632,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr2,fr33,fr6,fr51,fr213,fr274,fr275,fr319,fr219,fr176,fr81,fr52,fr318,fr288,fr18],[12,36592116,5592012,3702492,53215681,604944,19550424,44901840,21986267,5015440,52329038,22710638,159991540,31660611,762264,16843332,1018987,1504632,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr3,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr176,fr81,fr52,fr293,fr294,fr18],[12,36592116,5592012,3702492,124450828,10410408,604944,19550424,44901840,210601200,120178636,315871188,240238580,46706931,762264,16843332,59711040,3009264,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr2,fr33,fr6,fr34,fr45,fr213,fr274,fr265,fr275,fr219,fr89,fr296,fr42,fr18],[12,36592116,5592012,3702492,15999388,54234594,604944,19550424,1450458,24738540,88101756,60064864,164700540,21837624,178352372,762264,35103267,1558806,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr2,fr3,fr33,fr6,fr51,fr265,fr275,fr219,fr89,fr296,fr52,fr313,fr278,fr18],[12,36592116,5592012,3702492,14447716,69879592,120029672,604944,19550424,44901840,35390396,80055116,159991540,762264,31660611,16843332,20344076,1504632,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr2,fr33,fr6,fr51,fr213,fr274,fr275,fr319,fr219,fr89,fr296,fr52,fr318,fr288,fr18],[12,36592116,5592012,3702492,53215681,604944,19550424,44901840,21986267,5015440,52329038,22710638,159991540,762264,31660611,16843332,1018987,1504632,3258360]⟩,⟨[fr299,fr1,fr31,fr32,fr43,fr3,fr33,fr6,fr51,fr213,fr274,fr265,fr219,fr89,fr296,fr52,fr293,fr294,fr18],[12,36592116,5592012,3702492,124450828,10410408,604944,19550424,44901840,210601200,120178636,315871188,240238580,762264,46706931,16843332,59711040,3009264,3258360]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr265,fr275,fr161,fr148,fr269,fr41],[6,2796006,1851246,17395896,44545994,31241972,9551670,16311819,16614291,9775212,1504632,14029254,14967280,(-24518950),12478231,(-22728584),(-18296058),381132,1629180]⟩,⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr265,fr275,fr149,fr150,fr269,fr41],[6,2796006,1851246,17395896,44545994,31241972,9551670,16311819,16614291,9775212,1504632,14029254,14967280,(-24518950),12478231,(-16629898),6098686,381132,1629180]⟩]
private theorem frk16:FQ.allOk 18 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr299,fr31,fr32,fr43,fr2,fr3,fr44,fr25,fr5,fr6,fr7,fr8,fr45,fr265,fr275,fr151,fr146,fr269,fr41],[6,2796006,1851246,17395896,44545994,31241972,9551670,16311819,16614291,9775212,1504632,14029254,14967280,(-24518950),12478231,4432526,18296058,381132,1629180]⟩]
private theorem frk17:FQ.allOk 18 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr125,fr1,fr47,fr2,fr3,fr44,fr5,fr6,fr7,fr51,fr45,fr128,fr177,fr178,fr13,fr100,fr179,fr180,fr181,fr182],[60,152475300,829943940,321424608,39499736,276560272,6000,85008000,15099840,122500800,62815220,243602184,(-344408700),245297724,28492440,23192940,4342920,84843873,84843873,14167800]⟩,⟨[fr125,fr1,fr47,fr2,fr3,fr44,fr5,fr6,fr7,fr51,fr45,fr128,fr177,fr178,fr183,fr14,fr203,fr180,fr204,fr184],[60,152475300,829943940,321424608,39499736,276560272,6000,85008000,15099840,122500800,62815220,243602184,(-344408700),245297724,28492440,23192940,4342920,84843873,84843873,14167800]⟩,⟨[fr125,fr1,fr47,fr2,fr3,fr44,fr5,fr6,fr7,fr51,fr45,fr128,fr177,fr178,fr183,fr185,fr207,fr180,fr208,fr186],[60,152475300,829943940,321424608,39499736,276560272,6000,85008000,15099840,122500800,62815220,243602184,(-344408700),245297724,28492440,23192940,4342920,84843873,84843873,14167800]⟩,⟨[fr125,fr1,fr47,fr2,fr44,fr5,fr6,fr7,fr50,fr9,fr51,fr45,fr177,fr178,fr217,fr218,fr219,fr207,fr180,fr189],[1,2541255,10148122,7567643,109679,100,1416800,251664,3684277,6867278,2041680,3336013,(-5740145),3351440,474874,386549,361096,72382,861423,236130]⟩,⟨[fr131,fr47,fr2,fr5,fr6,fr7,fr8,fr9,fr126,fr132,fr177,fr178,fr233,fr234,fr141,fr235,fr236,fr191,fr214,fr237],[2,27664798,3172476,200,2833600,503328,4083360,1412296,15860538,5082510,(-11480290),4405752,949748,773098,2984182,472260,144764,8992805,6325439,434292]⟩,⟨[fr131,fr47,fr2,fr5,fr6,fr7,fr50,fr51,fr220,fr177,fr178,fr239,fr234,fr141,fr235,fr236,fr202,fr240,fr237,fr142],[2,17609457,14876564,200,2833600,503328,3773819,4083360,6281522,(-11480290),4405752,7930269,773098,2984182,472260,144764,949748,1717618,434292,(-5082510)]⟩,⟨[fr131,fr47,fr2,fr33,fr6,fr7,fr77,fr51,fr177,fr178,fr234,fr235,fr236,fr202,fr240,fr237,fr143,fr144,fr60,fr241],[2,27664798,3172276,200,2833600,503328,6281522,4083360,(-11480690),4405952,773098,472260,144764,949748,1717618,9427097,(-1290012),1694170,15860538,8992805]⟩,⟨[fr131,fr3,fr25,fr5,fr6,fr7,fr8,fr9,fr220,fr177,fr218,fr235,fr236,fr240,fr143,fr144,fr202,fr242,fr109,fr95],[1,9690939,6608178,6608278,1416800,251664,2041680,6608278,13832399,(-5739695),386549,236130,72382,472260,(-645006),847085,474874,603695,13215906,16034970]⟩,⟨[fr131,fr47,fr5,fr6,fr7,fr8,fr50,fr177,fr178,fr218,fr235,fr236,fr240,fr143,fr144,fr60,fr202,fr242,fr84,fr221],[1,4405302,100,1416800,251664,2041680,9427097,(-5740145),2202876,386549,236130,72382,472260,(-645006),847085,7930269,474874,603695,7224121,11013335]⟩,⟨[fr131,fr47,fr33,fr6,fr7,fr115,fr177,fr218,fr235,fr236,fr240,fr143,fr144,fr60,fr202,fr242,fr109,fr116,fr160,fr222],[1,13832399,100,1416800,251664,10398042,868583,386549,236130,72382,472260,(-645006),847085,16742173,474874,603695,3789114,3173921,2041680,7224121]⟩,⟨[fr131,fr47,fr2,fr33,fr6,fr7,fr50,fr51,fr220,fr177,fr218,fr235,fr236,fr240,fr143,fr144,fr60,fr202,fr242,fr111],[1,6608278,14481402,100,1416800,251664,4083360,2041680,3140761,868583,386549,236130,72382,472260,(-645006),847085,16742173,474874,603695,6608928]⟩,⟨[fr131,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr177,fr234,fr235,fr236,fr202,fr240,fr237,fr143,fr144,fr82,fr84,fr241],[2,27664798,3172476,4405752,4405952,2833600,503328,4083360,(-2668786),773098,472260,144764,949748,1717618,9427097,(-1290012),1694170,15860538,14448242,8992805]⟩,⟨[fr131,fr47,fr2,fr25,fr5,fr6,fr7,fr8,fr177,fr218,fr235,fr236,fr240,fr143,fr144,fr82,fr84,fr202,fr242,fr224],[1,4405302,11013335,2202876,2202976,1416800,251664,2041680,(-1334393),386549,236130,72382,472260,(-645006),847085,7930269,7224121,474874,603695,9427097]⟩,⟨[fr131,fr47,fr2,fr5,fr6,fr7,fr50,fr51,fr220,fr132,fr177,fr178,fr239,fr234,fr235,fr236,fr202,fr240,fr237,fr146],[2,17609457,14876564,200,2833600,503328,3773819,4083360,6281522,2098328,(-11480290),4405752,7930269,773098,472260,144764,949748,1717618,434292,2984182]⟩,⟨[fr299,fr1,fr43,fr2,fr3,fr44,fr33,fr6,fr7,fr8,fr45,fr128,fr177,fr178,fr13,fr100,fr179,fr180,fr181,fr182],[60,182960580,173958960,342609372,112768024,195342548,3024720,97752120,15046320,140292540,149672800,243976956,(-332285820),241012296,27960060,18512460,3811320,86253837,86253837,16291800]⟩]
private theorem frk18:FQ.allOk 19 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr299,fr1,fr43,fr2,fr3,fr44,fr33,fr6,fr7,fr8,fr45,fr128,fr177,fr178,fr183,fr14,fr203,fr180,fr204,fr184],[60,182960580,173958960,342609372,112768024,195342548,3024720,97752120,15046320,140292540,149672800,243976956,(-332285820),241012296,27960060,18512460,3811320,86253837,86253837,16291800]⟩,⟨[fr299,fr1,fr43,fr2,fr3,fr44,fr33,fr6,fr7,fr8,fr45,fr128,fr177,fr178,fr183,fr185,fr207,fr180,fr208,fr186],[60,182960580,173958960,342609372,112768024,195342548,3024720,97752120,15046320,140292540,149672800,243976956,(-332285820),241012296,27960060,18512460,3811320,86253837,86253837,16291800]⟩,⟨[fr299,fr1,fr43,fr2,fr3,fr44,fr33,fr6,fr7,fr8,fr45,fr177,fr178,fr219,fr183,fr185,fr207,fr180,fr232,fr186],[60,182960580,173958960,342609372,112768024,195342548,3024720,97752120,15046320,140292540,149672800,(-332285820),241012296,101038392,27960060,18512460,3811320,86253837,86253837,16291800]⟩,⟨[fr299,fr1,fr43,fr2,fr3,fr44,fr33,fr6,fr7,fr8,fr45,fr128,fr177,fr178,fr208,fr183,fr185,fr207,fr180,fr186],[60,182960580,173958960,342609372,112768024,195342548,3024720,97752120,15046320,140292540,149672800,243976956,(-332285820),241012296,86253837,27960060,18512460,3811320,86253837,16291800]⟩,⟨[fr299,fr1,fr43,fr2,fr44,fr4,fr33,fr6,fr7,fr8,fr45,fr177,fr178,fr239,fr217,fr218,fr219,fr207,fr180,fr189],[15,45740145,43489740,125433660,9054320,10775464,756180,24438030,3761580,35073135,37418200,(-39969599),25441707,55526731,6990015,4628115,18568395,952830,11618130,4072950]⟩,⟨[fr300,fr2,fr24,fr33,fr6,fr7,fr51,fr126,fr132,fr213,fr177,fr178,fr233,fr234,fr141,fr235,fr236,fr191,fr214,fr237],[6,44109106,15453296,302472,9775212,1504632,14029254,16843332,18296058,17395896,(-33228582),12600718,2796006,1851246,9886716,1629180,381132,27607883,19702271,1143396]⟩,⟨[fr300,fr43,fr2,fr4,fr33,fr6,fr7,fr51,fr115,fr177,fr178,fr239,fr234,fr141,fr235,fr236,fr202,fr240,fr237,fr142],[5,14496580,55396400,2254362,252060,8146010,1253860,11691045,14036110,(-4636927),1313171,39080073,1542705,8238930,1357650,317610,2330005,4258005,952830,(-15246715)]⟩,⟨[fr300,fr43,fr2,fr4,fr33,fr6,fr7,fr51,fr115,fr177,fr178,fr239,fr234,fr235,fr236,fr202,fr240,fr237,fr143,fr144],[15,43489740,166189200,6763086,756180,24438030,3761580,35073135,42108330,(-13910781),3939513,117240219,4628115,4072950,952830,6990015,12774015,2858490,(-9470075),15246715]⟩,⟨[fr300,fr43,fr2,fr4,fr33,fr6,fr7,fr51,fr115,fr132,fr177,fr178,fr239,fr218,fr235,fr236,fr191,fr202,fr237,fr146],[1,2899316,9376078,110232,50412,1629202,250772,2338209,2807222,1401557,(-2289947),943915,6453453,308541,271530,63522,543060,466001,499107,1647786]⟩]
private theorem frk19:FQ.allOk 19 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr192,fr1,fr47,fr2,fr3,fr5,fr6,fr7,fr51,fr45,fr35,fr36,fr177,fr178,fr209,fr183,fr185,fr207,fr195,fr210,fr186],[60,152475300,829943940,321424608,39499736,6000,85008000,15099840,122500800,62815220,276560272,276560272,(-344408700),245297724,95773308,28492440,23192940,4342920,84843873,84843873,14167800]⟩,⟨[fr192,fr1,fr47,fr2,fr3,fr5,fr6,fr7,fr51,fr45,fr35,fr36,fr193,fr177,fr178,fr212,fr183,fr185,fr207,fr195,fr186],[60,152475300,829943940,321424608,39499736,6000,85008000,15099840,122500800,62815220,276560272,276560272,243602184,(-344408700),245297724,84843873,28492440,23192940,4342920,84843873,14167800]⟩,⟨[fr125,fr47,fr2,fr3,fr44,fr5,fr6,fr7,fr51,fr45,fr127,fr177,fr178,fr13,fr217,fr218,fr147,fr225,fr226,fr180,fr227],[60,829943940,321424608,39499736,276560272,6000,85008000,15099840,122500800,62815220,152475300,(-344408700),245297724,8205867,20286573,23192940,396077484,14167800,4342920,71815113,13028760]⟩,⟨[fr125,fr47,fr2,fr3,fr44,fr5,fr6,fr7,fr50,fr51,fr45,fr127,fr177,fr178,fr217,fr218,fr147,fr225,fr226,fr180,fr228],[3,41192442,15732933,688882,12863435,300,4250400,754992,304755,6125040,3140761,7623765,(-17220435),11943360,1424622,1159647,20480469,708390,217146,4001049,651438]⟩,⟨[fr125,fr47,fr2,fr44,fr5,fr6,fr7,fr9,fr51,fr45,fr127,fr177,fr178,fr229,fr230,fr147,fr225,fr226,fr231,fr232,fr227],[2,27664798,8924844,4272750,200,2833600,503328,6785884,4083360,4355802,5082510,(-11480290),7281936,949748,773098,11612734,472260,144764,2236637,1292117,2157138]⟩,⟨[fr125,fr47,fr2,fr3,fr44,fr5,fr6,fr7,fr8,fr50,fr45,fr127,fr177,fr178,fr229,fr230,fr147,fr225,fr226,fr238,fr227],[3,34787286,20097177,690418,5718707,300,4250400,754992,6125040,6709911,7224121,7623765,(-17220435),10922904,1424622,1159647,17419101,708390,217146,1416780,3235707]⟩,⟨[fr299,fr43,fr2,fr3,fr44,fr33,fr6,fr7,fr8,fr45,fr127,fr177,fr178,fr100,fr217,fr218,fr147,fr225,fr226,fr180,fr227],[60,173958960,342609372,112768024,195342548,3024720,97752120,15046320,140292540,149672800,182960580,(-332285820),241012296,4236243,27960060,14276217,426937536,16291800,3811320,74819877,11433960]⟩,⟨[fr299,fr43,fr2,fr44,fr4,fr33,fr6,fr7,fr8,fr9,fr45,fr127,fr177,fr178,fr217,fr218,fr147,fr225,fr226,fr180,fr228],[3,8697948,17426616,1999850,1255843,151236,4887606,752316,7014627,18983202,13811374,9148029,(-11590919),9059081,1398003,925623,20754582,814590,190566,3952806,571698]⟩,⟨[fr299,fr43,fr2,fr44,fr33,fr6,fr7,fr8,fr45,fr127,fr213,fr177,fr178,fr229,fr230,fr147,fr225,fr226,fr231,fr232,fr227],[6,13554108,30543430,8195312,302472,9775212,1504632,14029254,14967280,18296058,3841788,(-33228582),20321582,2796006,1851246,33049308,1629180,381132,9449119,6190759,5790648]⟩,⟨[fr299,fr2,fr44,fr4,fr33,fr6,fr7,fr8,fr45,fr127,fr213,fr177,fr178,fr239,fr229,fr230,fr147,fr225,fr226,fr231,fr227],[15,141197640,20488280,9579286,756180,24438030,3761580,35073135,37418200,45740145,43489740,(-44754311),31645383,21374509,6990015,4628115,82623270,4072950,952830,8145900,14476620]⟩]
private theorem frk20:FQ.allOk 20 frc20=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG128_aux_0_63:MixRules62 .aux 128 ⟨17622263,17622163,-16742173,5740345,8092704,-13832449,-868583,0,2541255,50,251664,2041680,-7252480,1416800,474874,386549,72382⟩ 236130:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.so h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.so h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor un yn ya ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz av ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d2x2 d2x3
     ·rcases step53 k (35) with d3x0|d3x0
      ·rcases step53 p (479) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (34) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi um ut rb ez ezr erz hz.hw z0x0 z0x1 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor un yn ya ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor un yn ya ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases step53 r (32) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 7 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x1 d0x0 d0x1 d0x2 d3x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 30 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have hpCopy:=hp;rcases hpCopy with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (64) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x2 d0x1 d1x2 d2x0 d3x0 d5x1 d5x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 12 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 13 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 14 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
      ·rcases step53 r (129) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 hg d0x0 d2x0 d3x1 d3x3 d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (64) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 15 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 16 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 17 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x1 d0x1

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 21 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 22 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 22 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 23 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 24 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 24 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.cz h.pay.pos ut av yn ya hk hs g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.so h.cz h.pay.pos ut av yn ya hg hk hs wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 0 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hk hs g0x0 wax1 wax2 wax3 d3x3 d4x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.so h.cz h.pay.pos re un ut av hk hs lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.so h.cz h.pay.pos re un ut av hk hs lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.so h.cz h.pay.pos re un ut av hk hs lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um ut hk hs g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 1 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um ut hk hs g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d2x2 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d7x0 d7x1 d7x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av cm hk hs hL lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos re ut av cm hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 4 ζ h.q.he.2 h.q.hi h.q.ha h.so h.cz h.pay.pos un ut av cm hk hs lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 4 ζ h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos h.pay.pole.1 re av cm hk hs lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 5 ζ h.q.he.2 h.q.hi h.so h.cz h.pay.pos re ut ue hk hs rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 6 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um ut hk hs xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 k (0) with d6x0|d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 7 ζ h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 8 ζ h.q.he.2 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 9 ζ h.q.he.2 h.bi h.cz h.pay.pos uk hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0 d7x0 d7x1 d7x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 10 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 13 ζ h.q.he.2 h.q.hi h.so h.cz h.pay.pos re ut ue cm hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (127) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (63) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 h.q.he.2 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (44) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos un ut av hg la high.eq wax0 wax1 wax2 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut uv la high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 7 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (373) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 b (0) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 9 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 11 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (85) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 14 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk14 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem mixG128_aux_1_63:MixRules62 .aux 128 ⟨17811183,17760771,-16682566,5538097,8245902,-13783400,-762262,0,3049343,16682716,250772,2338209,-7434229,1629202,466001,308541,63522⟩ 271530:=by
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
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 13 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 re uk ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 14 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.pay.pos h.pay.pole.1 re uk ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases step53 k (35) with d3x0|d3x0
      ·rcases step53 p (479) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit re ut z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (34) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi um ut rb ezr erz z0x0 z0x1 d0x1 d0x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (15) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 5 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 18 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 6 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 h.pay.floor ut av uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 15 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 16 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·have hpCopy:=hp;rcases hpCopy with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 17 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 13 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut av cm hg ie gr her z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 15 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 16 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1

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
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearAux67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk18 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 17 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 18 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 18 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 20 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk15 20 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hk hs g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (31) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 0 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
       ·rcases step53 k (21) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 18 ζ h.q.hc h.q.hv.1 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um av hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x2
         ·have vr:=hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 20 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d6x0 d6x5
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av hk hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av hk hs rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av hk hs rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 21 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut ur hk hs rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 6 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 7 ζ h.q.he.1 h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un av cm hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 8 ζ h.q.he.1 h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm ie hk hs lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 5 ζ h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv cm ie hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk20 9 ζ h.q.hi h.q.ha h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 av cm ie hk hs rv lmu xmu g0x0 y2 y d0x0 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 6 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk hk hs rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 7 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk19 8 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk cm hk hs rv xmu y2 y d0x0 d1x0 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (89) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 a (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (83) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 22 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x2 d1x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1 d3x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 10 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 p (399) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 12 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 14 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x2 d2x0 d3x0 d3x1 d3x5
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.ha hg lm d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 15 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 25 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk17 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
