import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53

set_option Elab.async false

set_option linter.all false

section UnitLocalA64At256x65
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def price1fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18615896 (.sub (.v 0) (.v 1))) (.mul 15706420 (.v 1))) (.mul (-16428668) (.v 2))) (.mul 4985999 (.v 3))) (.mul 8589070 (.sub (.v 4) (.v 5)))) (.mul (-13574469) (.v 6))) (.mul 4640071 (.v 7))) (.mul 246974 (.v 8))) (.mul 3601286 (.v 9))) (.mul 2269730 (.v 10))) (.mul 456859 (.v 11))) (.mul 177168 (.v 12))) (.mul 378288 (.v 13))) (.k 0)
private noncomputable def price1fr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def price1fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def price1fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def price1fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def price1fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def price1fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def price1fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def price1fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def price1fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price1fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def price1fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def price1fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def price1fr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def price1fr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def price1fr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def price1fr16:FQ.R:=.le (.k 256) (.v 10)
private noncomputable def price1fr17:FQ.R:=.le (.mul (-6) (.k 256)) (.v 13)
private noncomputable def price1fr18:FQ.R:=.le (.neg (.k 256)) (.v 11)
private noncomputable def price1fr19:FQ.R:=.le (.mul (-2) (.k 256)) (.v 12)
private noncomputable def price1fr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def price1fr21:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def price1fr22:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def price1fr23:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def price1fr24:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def price1fr25:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def price1fr26:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 256)
private noncomputable def price1fr27:FQ.R:=.le (.mul (-4) (.k 256)) (.v 13)
private noncomputable def price1fr28:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price1fr29:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def price1fr30:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def price1fr31:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def price1fr32:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def price1fr33:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 256)
private noncomputable def price1fr34:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def price1fr35:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def price1fr36:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def price1fr37:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def price1fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price1fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def price1fr40:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def price1fr41:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 14))
private noncomputable def price1fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price1fr43:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def price1fr44:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def price1fr45:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def price1fr46:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def price1fr47:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def price1fr48:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def price1fr49:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def price1fr50:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def price1fr51:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def price1fr52:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 15))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price1fr53:FQ.R:=.le (.v 3) (.k 71)
private noncomputable def price1fr54:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price1fr55:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price1fr56:FQ.R:=.le (.add (.k 71) (.k 1)) (.v 3)
private noncomputable def price1fr57:FQ.R:=.le (.v 8) (.k 974)
private noncomputable def price1fr58:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def price1fr59:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def price1fr60:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.k 256)
private noncomputable def price1fr61:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 6))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 5))
private noncomputable def price1fr62:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 5) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price1fr63:FQ.R:=.le (.v 5) (.k 974)
private noncomputable def price1fr64:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def price1fr65:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def price1fr66:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def price1fr67:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def price1fr68:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def price1fr69:FQ.R:=.le (.v 8) (.k 975)
private noncomputable def price1fr70:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def price1fr71:FQ.R:=.le (.add (.k 974) (.k 1)) (.v 8)
private noncomputable def price1fr72:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def price1fr73:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def price1fr74:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def price1fr75:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def price1fr76:FQ.R:=.le (.add (.k 975) (.k 1)) (.v 8)
private noncomputable def price1fr77:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 15))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def price1fr78:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def price1fr79:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def price1fr80:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def price1fr81:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def price1fr82:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def price1fr83:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 256))
private noncomputable def price1fr84:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 31))
private noncomputable def price1fr85:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 256))
private noncomputable def price1fr86:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def price1fr87:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price1fr88:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def price1fr89:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def price1fr90:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def price1fr91:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def price1fr92:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 14)))
private noncomputable def price1fr93:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def price1fr94:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def price1fr95:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 14))) (.k 1)) (.v 3)
private noncomputable def price1fr96:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def price1fr97:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def price1fr98:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def price1fr99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def price1fr100:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def price1fr101:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def price1fr102:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def price1fr103:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def price1fr104:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def price1fr105:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def price1fr106:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def price1fr107:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def price1fr108:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def price1fr109:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def price1fr110:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 256))
private noncomputable def price1fr111:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def price1fr112:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18615896 (.sub (.v 0) (.v 1))) (.mul 15706420 (.v 1))) (.mul (-16428668) (.v 2))) (.mul 4985999 (.v 3))) (.mul 8589070 (.sub (.v 4) (.v 5)))) (.mul (-13574469) (.v 6))) (.mul 4640071 (.v 7))) (.mul 50 (.v 6))) (.mul 246974 (.v 8))) (.mul 3601286 (.v 9))) (.mul (-8033214) (.v 10))) (.mul 2269730 (.v 11))) (.mul 456859 (.v 12))) (.mul 177168 (.v 13))) (.mul 378288 (.v 14))) (.k 0)
private noncomputable def price1fr113:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def price1fr114:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def price1fr115:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def price1fr116:FQ.R:=.le (.sub (.v 10) (.k 256)) (.v 7)
private noncomputable def price1fr117:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def price1fr118:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def price1fr119:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def price1fr120:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def price1fr121:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def price1fr122:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def price1fr123:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def price1fr124:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def price1fr125:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price1fr126:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def price1fr127:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 256)
private noncomputable def price1fr128:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def price1fr129:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def price1fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 256))
private noncomputable def price1fr131:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def price1fr132:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def price1fr133:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def price1fr134:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price1fr135:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def price1fr136:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def price1fr137:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def price1fr138:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def price1fr139:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def price1fr140:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def price1fr141:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def price1fr142:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def price1fr143:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def price1fr144:FQ.R:=.le (.mul 2 (.k 256)) (.v 12)
private noncomputable def price1fr145:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def price1fr146:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def price1fr147:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def price1fr148:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def price1fr149:FQ.R:=.le (.mul 7 (.k 256)) (.v 14)
private noncomputable def price1fr150:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def price1fr151:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price1fr152:FQ.R:=.eq (.v 10) (.k 256)
private noncomputable def price1fr153:FQ.R:=.le (.mul 4 (.k 256)) (.v 12)
private noncomputable def price1fr154:FQ.R:=.le (.mul 3 (.k 256)) (.v 13)
private noncomputable def price1fr155:FQ.R:=.le (.mul 15 (.k 256)) (.v 14)
private noncomputable def price1fr156:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def price1fr157:FQ.R:=.le (.mul 3 (.v 15)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price1fr158:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def price1fr159:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def price1fr160:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def price1fr161:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price1fr162:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price1fr163:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 12)
private noncomputable def price1fr164:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 13)
private noncomputable def price1fr165:FQ.R:=.le (.mul 2 (.k 256)) (.v 10)
private noncomputable def price1fr166:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def price1fr167:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def price1fr168:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 13)
private noncomputable def price1fr169:FQ.R:=.le (.add (.mul (-4) (.k 256)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def price1fr170:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 256))
private noncomputable def price1fr171:FQ.R:=.le (.mul 2 (.k 256)) (.v 0)
private noncomputable def price1fr172:FQ.R:=.eq (.v 0) (.k 256)
private noncomputable def price1fr173:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def price1fr174:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def price1fr175:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def price1fr176:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def price1fr177:FQ.R:=.eq (.v 10) (.mul 3 (.k 256))
private noncomputable def price1fr178:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def price1fr179:FQ.R:=.le (.mul 4 (.k 256)) (.v 7)
private noncomputable def price1fr180:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def price1fr181:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def price1fr182:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def price1fr183:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def price1fr184:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 256))
private noncomputable def price1fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 256))
private noncomputable def price1fr186:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def price1fr187:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def price1fr188:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def price1fr189:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 256))
private noncomputable def price1fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 256))
private noncomputable def price1fr191:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 256))
private noncomputable def price1fr192:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def price1fr193:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def price1fr194:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def price1fr195:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def price1fr196:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 256))
private noncomputable def price1fr197:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def price1fr198:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def price1fr199:FQ.R:=.le (.v 15) (.k 333)
private noncomputable def price1fr200:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def price1fr201:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def price1fr202:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 5)
private noncomputable def price1fr203:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 5)) (.v 7)) (.v 4))
private noncomputable def price1fr204:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 256))
private noncomputable def price1fr205:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def price1fr206:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def price1fr207:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 0)
private noncomputable def price1fr208:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 89))
private noncomputable def price1fr209:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def price1fr210:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def price1fr211:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price1fr212:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def price1fr213:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def price1fr214:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def price1fr215:FQ.R:=.le (.k 256) (.v 2)
private noncomputable def price1fr216:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 2)) (.v 4)) (.v 1))
private noncomputable def price1fr217:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 256))
private noncomputable def price1fr218:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def price1fr219:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def price1fr220:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def price1fr221:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def price1fr222:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def price1fr223:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def price1fr224:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price1fr225:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 256))
private noncomputable def price1fr226:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price1fr227:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def price1fr228:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def price1fr229:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def price1fr230:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def price1fr231:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def price1fr232:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 256))
private noncomputable def price1fr233:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def price1fr234:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def price1fr235:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price1fr236:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def price1fr237:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def price1fr238:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def price1fr239:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def price1fr240:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def price1fr241:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def price1fr242:FQ.R:=.le (.v 8) (.k 834)
private noncomputable def price1fr243:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 8)
private noncomputable def price1fr244:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 5))))
private noncomputable def price1fr245:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 3))
private noncomputable def price1fr246:FQ.R:=.eq (.v 5) (.k 256)
private noncomputable def price1fr247:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def price1fr248:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price1fr249:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def price1fr250:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price1fr251:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def price1fr252:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price1fr253:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def price1fr254:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def price1fr255:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def price1fr256:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def price1fr257:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price1fr258:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price1fr259:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price1fr260:FQ.R:=.eq (.v 10) (.mul 2 (.k 256))
private noncomputable def price1fr261:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def price1fr262:FQ.R:=.le (.mul 4 (.k 256)) (.v 10)
private noncomputable def price1fr263:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1863886124 (.sub (.v 0) (.v 1))) (.mul 1748463145 (.v 1))) (.mul (-2590243897) (.v 2))) (.mul 494809442 (.v 3))) (.mul 862049356 (.sub (.v 4) (.v 5)))) (.mul (-1356851778) (.v 6))) (.mul 15000000020 (.v 7))) (.mul 24685990 (.v 8))) (.mul 363746832 (.v 9))) (.mul 15000010000 (.v 10))) (.mul 43702798 (.v 11))) (.mul 15834226 (.v 12))) (.mul 38993704 (.v 13))) (.k 0)
private noncomputable def price1fr264:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def price1fr265:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def price1fr266:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def price1fr267:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.neg (.k 256))
private noncomputable def price1fr268:FQ.R:=.le (.v 0) (.add (.v 1) (.v 4))
private noncomputable def price1fr269:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 31))
private noncomputable def price1fr270:FQ.R:=.eq (.v 3) (.k 0)
private noncomputable def price1fr271:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 32))
private noncomputable def price1fr272:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price1fr273:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def price1fr274:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 15)) (.v 0))
private noncomputable def price1fr275:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.neg (.k 256))
private noncomputable def price1fr276:FQ.R:=.le (.v 15) (.neg (.k 1))
private noncomputable def price1fr277:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price1fr278:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1863886124 (.sub (.v 0) (.v 1))) (.mul 1748463145 (.v 1))) (.mul (-2590243897) (.v 2))) (.mul 494809442 (.v 3))) (.mul 862049356 (.sub (.v 4) (.v 5)))) (.mul (-1356851778) (.v 6))) (.mul 15000000020 (.v 7))) (.mul 2095469465 (.v 6))) (.mul 24685990 (.v 8))) (.mul 363746832 (.v 9))) (.mul (-807211427) (.v 10))) (.mul 15000010000 (.v 11))) (.mul 43702798 (.v 12))) (.mul 15834226 (.v 13))) (.mul 38993704 (.v 14))) (.k 0)
private noncomputable def price1fr279:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 10))) (.v 15)) (.v 4))) (.v 17)
private noncomputable def price1fr280:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 15)
private noncomputable def price1fr281:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 3 (.k 256))
private noncomputable def price1fr282:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 4 (.k 256))
private noncomputable def price1fr283:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 256))
private noncomputable def price1fr284:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def price1fr285:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 2))
private noncomputable def price1fr286:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 6)) (.v 3)) (.v 5))
private noncomputable def price1fr287:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def price1fr288:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def price1fr289:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def price1fr290:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def price1fr291:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 4)) (.v 6)) (.v 2))
private noncomputable def price1fr292:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def price1fr293:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 85))
private noncomputable def price1fr294:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def price1fr295:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price1fr296:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def price1fr297:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def price1fr298:FQ.R:=.le (.v 8) (.k 829)
private noncomputable def price1fr299:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 8)
private noncomputable def price1fr300:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price1fr301:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def price1frc0:List FQ.C:=[⟨[price1fr50,price1fr51],[1,1]⟩,⟨[price1fr73,price1fr74],[1,1]⟩,⟨[price1fr51,price1fr50],[1,1]⟩,⟨[price1fr171,price1fr172],[1,1]⟩]
private theorem price1frk0:FQ.allOk 1 price1frc0=true:=by decide +kernel
@[reducible] private noncomputable def price1frc1:List FQ.C:=[⟨[price1fr159,price1fr51,price1fr160],[1,1,1]⟩,⟨[price1fr159,price1fr207,price1fr208],[1,1,1]⟩,⟨[price1fr296,price1fr51,price1fr160],[1,1,1]⟩]
private theorem price1frk1:FQ.allOk 2 price1frc1=true:=by decide +kernel
@[reducible] private noncomputable def price1frc2:List FQ.C:=[⟨[price1fr215,price1fr216,price1fr217,price1fr218,price1fr219,price1fr220],[12,(-6),1,(-6),2,10]⟩,⟨[price1fr227,price1fr2,price1fr267,price1fr268,price1fr269],[4,4,1,4,4]⟩,⟨[price1fr267,price1fr268,price1fr74,price1fr270,price1fr271],[1,4,(-4),4,4]⟩]
private theorem price1frk2:FQ.allOk 5 price1frc2=true:=by decide +kernel
@[reducible] private noncomputable def price1frc3:List FQ.C:=[⟨[price1fr44,price1fr81,price1fr82,price1fr83,price1fr84],[4,4,4,1,4]⟩,⟨[price1fr20,price1fr43,price1fr44,price1fr200,price1fr201,price1fr194,price1fr202],[14,6,2,2,1,4,6]⟩,⟨[price1fr227,price1fr44,price1fr59,price1fr8,price1fr228,price1fr229,price1fr230],[5,3,3,3,4,1,6]⟩,⟨[price1fr227,price1fr2,price1fr251,price1fr252,price1fr64,price1fr253],[2,1,1,1,(-3),1]⟩]
private theorem price1frk3:FQ.allOk 6 price1frc3=true:=by decide +kernel
@[reducible] private noncomputable def price1frc4:List FQ.C:=[⟨[price1fr44,price1fr59,price1fr8,price1fr228,price1fr229,price1fr285,price1fr286,price1fr287],[3,3,5,6,1,(-1),1,9]⟩,⟨[price1fr227,price1fr59,price1fr228,price1fr291,price1fr292,price1fr293,price1fr64,price1fr294],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem price1frk4:FQ.allOk 7 price1frc4=true:=by decide +kernel
@[reducible] private noncomputable def price1frc5:List FQ.C:=[⟨[price1fr8,price1fr20,price1fr43,price1fr44,price1fr45,price1fr46,price1fr47,price1fr48,price1fr49],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[price1fr21,price1fr59,price1fr60,price1fr61,price1fr62,price1fr63,price1fr64,price1fr65,price1fr66],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[price1fr20,price1fr43,price1fr78,price1fr44,price1fr180,price1fr181,price1fr182,price1fr183,price1fr184],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price1fr20,price1fr43,price1fr78,price1fr44,price1fr180,price1fr181,price1fr182,price1fr183,price1fr185],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price1fr20,price1fr78,price1fr44,price1fr180,price1fr181,price1fr183,price1fr193,price1fr194,price1fr50],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[price1fr20,price1fr43,price1fr78,price1fr44,price1fr180,price1fr181,price1fr183,price1fr193,price1fr195],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[price1fr20,price1fr43,price1fr44,price1fr45,price1fr181,price1fr203,price1fr204,price1fr194,price1fr205],[14,6,2,2,12,(-6),1,10,6]⟩,⟨[price1fr70,price1fr244,price1fr245,price1fr246,price1fr247,price1fr248,price1fr237,price1fr249],[14,4,12,8,(-3),6,6,12]⟩]
private theorem price1frk5:FQ.allOk 8 price1frc5=true:=by decide +kernel
@[reducible] private noncomputable def price1frc6:List FQ.C:=[⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr5,price1fr31,price1fr27,price1fr37,price1fr56,price1fr71,price1fr58,price1fr72],[1,4640071,456859,177168,13574469,15706420,2909476,2269730,4294535,378288,693249,4985999,246974,16428668,8589070]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr5,price1fr31,price1fr27,price1fr37,price1fr58,price1fr56,price1fr71,price1fr72],[1,15000000020,43702798,15834226,1356851778,1748463145,115422979,15000010000,431024678,38993704,67277846,2590243897,494809442,24685990,862049356]⟩]
private theorem price1frk6:FQ.allOk 14 price1frc6=true:=by decide +kernel
@[reducible] private noncomputable def price1frc7:List FQ.C:=[⟨[price1fr0,price1fr1,price1fr2,price1fr3,price1fr4,price1fr5,price1fr6,price1fr7,price1fr8,price1fr9,price1fr10,price1fr11,price1fr12,price1fr13,price1fr14,price1fr15],[1,4640071,5359986,2909176,300,2269730,246974,3601286,3228935,5360735,3228635,4985099,(-4985399),456859,177168,378288]⟩,⟨[price1fr0,price1fr1,price1fr2,price1fr3,price1fr4,price1fr6,price1fr7,price1fr8,price1fr9,price1fr10,price1fr11,price1fr12,price1fr13,price1fr14,price1fr16,price1fr17],[1,4640071,5359986,2909176,300,246974,3601286,3228935,5360735,3228635,4985099,(-4985399),456859,177168,2269730,378288]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr31,price1fr24,price1fr10,price1fr27,price1fr56,price1fr75,price1fr76],[2,9280142,913718,354336,47118509,5818952,4539460,5734871,4321900,2880672,21440540,5708398,756576,9971998,5734871,493948]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr78,price1fr20,price1fr3,price1fr7,price1fr31,price1fr79,price1fr24,price1fr10,price1fr11,price1fr26,price1fr16,price1fr17],[12,55680852,5482308,2126016,83759788,212410228,34913712,5839212,13666716,987896,83752588,43795080,119105748,(-24836957),27236760,4539456]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr78,price1fr20,price1fr3,price1fr5,price1fr7,price1fr31,price1fr79,price1fr24,price1fr10,price1fr11,price1fr80,price1fr17],[12,55680852,5482308,2126016,83759788,212410228,34913712,27236760,5839212,13666716,987896,83752588,43795080,119105748,24836957,4539456]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr2,price1fr3,price1fr4,price1fr5,price1fr6,price1fr85,price1fr86,price1fr27,price1fr87,price1fr58,price1fr88,price1fr89],[12,55680852,5482308,39880792,148589048,14969716,19943996,27236760,2963688,(-4985999),2126016,4539456,123012836,117368032,103068840,43215432]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr78,price1fr2,price1fr3,price1fr5,price1fr6,price1fr7,price1fr85,price1fr86,price1fr27,price1fr87,price1fr58,price1fr88,price1fr90],[4,18560284,1827436,2400,62825680,11637904,9078920,987896,14405144,(-4985999),708672,1513152,54300276,65714672,34356280,19943996]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr20,price1fr44,price1fr4,price1fr5,price1fr6,price1fr7,price1fr24,price1fr85,price1fr86,price1fr27,price1fr88,price1fr94],[2,9280142,913718,23655523,24936355,7756117,13575069,4539460,493948,7202572,3493415,4294535,354336,756576,17178140,30753209]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr2,price1fr3,price1fr5,price1fr6,price1fr7,price1fr85,price1fr86,price1fr27,price1fr40,price1fr102,price1fr103,price1fr88,price1fr104],[2,9280142,913718,31412840,5818952,4539460,493948,7202572,4294535,354336,756576,30753209,32857336,13575069,17178140,27148938]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr2,price1fr3,price1fr5,price1fr6,price1fr105,price1fr31,price1fr106,price1fr85,price1fr86,price1fr27,price1fr87,price1fr107,price1fr58],[4,18560284,1827436,62823280,11637904,9078920,987896,5545992,14405144,2400,(-4985399),708672,1513152,54297876,19943996,65714672]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr2,price1fr3,price1fr5,price1fr6,price1fr7,price1fr108,price1fr85,price1fr86,price1fr27,price1fr109,price1fr102,price1fr88,price1fr104],[2,9280142,913718,21440842,5818952,4539460,493948,7202572,9971998,4294535,354336,756576,17178140,(-4264800),17178140,27148938]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr4,price1fr6,price1fr31,price1fr99,price1fr24,price1fr106,price1fr85,price1fr16,price1fr17],[6,27840426,2741154,1063008,11670814,82564106,10257854,7199002,1481844,21607716,8318988,69776000,58733422,12883605,13618380,2269728]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr4,price1fr5,price1fr6,price1fr31,price1fr99,price1fr24,price1fr106,price1fr110,price1fr111],[6,27840426,2741154,1063008,11670814,82564106,10257854,7199002,13618380,1481844,21607716,8318988,69776000,58733422,12883605,2269728]⟩,⟨[price1fr263,price1fr1,price1fr2,price1fr3,price1fr4,price1fr5,price1fr6,price1fr7,price1fr8,price1fr9,price1fr10,price1fr11,price1fr12,price1fr13,price1fr14,price1fr15],[2,30000000040,2383840727,230838938,7020,30000020000,49371980,727493664,1600639053,123473699,1600632033,989597824,(-989604844),87405596,31668452,77987408]⟩,⟨[price1fr263,price1fr1,price1fr2,price1fr3,price1fr4,price1fr6,price1fr7,price1fr8,price1fr9,price1fr10,price1fr11,price1fr12,price1fr13,price1fr14,price1fr16,price1fr17],[2,30000000040,2383840727,230838938,7020,49371980,727493664,1600639053,123473699,1600632033,989597824,(-989604844),87405596,31668452,30000020000,77987408]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr5,price1fr30,price1fr31,price1fr27,price1fr37,price1fr58,price1fr56,price1fr75,price1fr76],[1,15000000020,43702798,15834226,1356851778,1317438467,115422979,15000010000,431024678,431024678,38993704,67277846,2590243897,494809442,431024678,24685990]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr78,price1fr20,price1fr43,price1fr3,price1fr7,price1fr31,price1fr79,price1fr10,price1fr11,price1fr26,price1fr16,price1fr17],[6,90000000120,262216788,95005356,42120,3833895676,3093053482,692537874,325150860,672402612,49371980,2209977336,5931175452,(-1235933963),90000060000,233962224]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr78,price1fr20,price1fr43,price1fr3,price1fr5,price1fr7,price1fr31,price1fr79,price1fr10,price1fr11,price1fr80,price1fr17],[6,90000000120,262216788,95005356,42120,3833895676,3093053482,692537874,90000060000,325150860,672402612,49371980,2209977336,5931175452,1235933963,233962224]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr2,price1fr44,price1fr4,price1fr5,price1fr6,price1fr85,price1fr86,price1fr27,price1fr87,price1fr58,price1fr88,price1fr89],[6,90000000120,262216788,1979195648,8214460092,297081010,989618884,90000060000,148115940,(-247404721),95005356,233962224,6161915020,11582987846,5172296136,2182480992]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr78,price1fr2,price1fr3,price1fr5,price1fr6,price1fr7,price1fr85,price1fr86,price1fr27,price1fr87,price1fr58,price1fr88,price1fr90],[2,30000000040,87405596,14040,3496926290,230845958,30000020000,49371980,727493664,(-247404721),31668452,77987408,2713717596,5180487794,1724098712,989618884]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr20,price1fr44,price1fr4,price1fr5,price1fr6,price1fr7,price1fr24,price1fr85,price1fr86,price1fr27,price1fr88,price1fr94],[1,15000000020,43702798,1185449705,294875772,563006420,678429399,15000010000,24685990,363746832,171402073,215512339,15834226,38993704,862049356,1540478755]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr2,price1fr3,price1fr5,price1fr6,price1fr7,price1fr85,price1fr86,price1fr27,price1fr40,price1fr102,price1fr103,price1fr88,price1fr104],[1,15000000020,43702798,1748463145,115422979,15000010000,24685990,363746832,215512339,15834226,38993704,1540478755,2590243897,678429399,862049356,1356851778]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr2,price1fr3,price1fr5,price1fr6,price1fr31,price1fr106,price1fr85,price1fr86,price1fr27,price1fr107,price1fr37,price1fr87,price1fr58],[2,30000000040,87405596,3496912250,230845958,30000020000,49371980,862049356,14040,(-247401211),31668452,77987408,989618884,134555692,2713703556,5180487794]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr78,price1fr2,price1fr3,price1fr5,price1fr6,price1fr7,price1fr85,price1fr86,price1fr27,price1fr107,price1fr102,price1fr88,price1fr272],[2,30000000040,87405596,14040,3496926290,230845958,30000020000,49371980,727493664,(-247404721),31668452,77987408,989618884,5180487794,1724098712,2713717596]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr43,price1fr3,price1fr6,price1fr31,price1fr115,price1fr24,price1fr108,price1fr106,price1fr85,price1fr16,price1fr17],[1,15000000020,43702798,15834226,1857673668,109217543,115422979,24685990,363746832,134555692,1356851778,494809442,862049356,215512339,15000010000,38993704]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr43,price1fr3,price1fr5,price1fr6,price1fr31,price1fr115,price1fr24,price1fr108,price1fr106,price1fr110,price1fr111],[1,15000000020,43702798,15834226,1857673668,109217543,115422979,15000010000,24685990,363746832,134555692,1356851778,494809442,862049356,215512339,38993704]⟩]
private theorem price1frk7:FQ.allOk 15 price1frc7=true:=by decide +kernel
@[reducible] private noncomputable def price1frc8:List FQ.C:=[⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr20,price1fr21,price1fr3,price1fr5,price1fr22,price1fr23,price1fr24,price1fr10,price1fr11,price1fr25,price1fr26,price1fr27,price1fr28],[36,167042556,16446924,6378048,229404048,96362740,104741136,81710280,1688492,37701352,118824320,62038372,270116840,361795348,(-120276695),13618368,7202572]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr31,price1fr32,price1fr24,price1fr10,price1fr33,price1fr27,price1fr34],[6,27840426,2741154,1063008,4772346,12900634,17456856,13618380,59552874,2919606,6833358,493948,54776928,21897540,(-27306697),2269728,59552874]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr2,price1fr20,price1fr21,price1fr3,price1fr5,price1fr30,price1fr35,price1fr31,price1fr36,price1fr33,price1fr27,price1fr37,price1fr38],[4,18560284,1827436,708672,7317428,23568120,12351100,11637904,9078920,4939480,2247260,17178140,49580876,(-9925479),1513152,2772996,493948]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr20,price1fr3,price1fr5,price1fr30,price1fr7,price1fr8,price1fr10,price1fr36,price1fr33,price1fr27,price1fr39],[4,18560284,1827436,708672,7406820,17196388,23127960,11637904,9078920,14818440,14405144,34356280,34356280,10065036,(-9925479),1513152,493948]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr20,price1fr40,price1fr3,price1fr5,price1fr7,price1fr35,price1fr31,price1fr9,price1fr36,price1fr33,price1fr27,price1fr41,price1fr42],[4,18560284,1827436,708672,3819800,4800,11637904,9078920,883318,9748272,13521826,7312628,34767236,(-9925479),1513152,7406820,493948]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr8,price1fr24,price1fr10,price1fr33,price1fr27,price1fr52,price1fr53],[1,4640071,456859,177168,2647696,4831014,2909476,2269730,9878960,3601286,3649590,4190008,6119330,(-3087175),378288,123487,2423221]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr3,price1fr5,price1fr31,price1fr24,price1fr26,price1fr27,price1fr37,price1fr54,price1fr55,price1fr56,price1fr57,price1fr58],[54,250563834,24670386,9567072,113295943,157111704,122565420,231904890,538129218,4294535,20427552,37435446,2576721,13742512,939191406,33044382,349018854]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr2,price1fr20,price1fr3,price1fr5,price1fr7,price1fr8,price1fr10,price1fr26,price1fr27,price1fr54,price1fr55,price1fr56,price1fr67],[545,2528838695,248988155,96556560,4958168510,5298745160,1585664420,1237002850,1962700870,9571326070,7126184610,(-584292015),206166960,28539767,25840432,2555409355,1895574880]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr3,price1fr5,price1fr31,price1fr24,price1fr26,price1fr27,price1fr37,price1fr55,price1fr56,price1fr68,price1fr69,price1fr58,price1fr70],[98,454726958,44772182,17362464,285128648,222433540,420864430,1183893517,146404445,37072224,67938402,29280889,2245481242,439213335,63639215,426115947,915124480]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr19,price1fr29,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr8,price1fr24,price1fr10,price1fr36,price1fr33,price1fr27,price1fr77],[4,18560284,1827436,708672,10776860,23705308,11637904,9078920,34576360,14405144,14598360,16387880,24477320,186076,(-9925479),1513152,493948]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr2,price1fr3,price1fr4,price1fr5,price1fr7,price1fr22,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96],[4,18560284,1827436,53309980,11660336,1367620,10270284,9078920,14405144,987896,19251763,708672,1513152,24633536,34356280,84313648,42650772]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr2,price1fr3,price1fr4,price1fr5,price1fr7,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96,price1fr97],[4,18560284,1827436,51828136,25490880,3343412,8294492,9078920,14405144,19251763,708672,1513152,32536704,34356280,100119984,42650772,493948]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr2,price1fr3,price1fr4,price1fr5,price1fr7,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96,price1fr54],[12,55680852,5482308,155484408,66593680,5090756,29822956,27236760,43215432,66399379,2126016,4539456,77852192,103068840,325057352,103254916,1481844]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr2,price1fr3,price1fr4,price1fr5,price1fr7,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96,price1fr98],[12,55680852,5482308,155484408,56714720,151276,34762436,27236760,43215432,67634249,2126016,4539456,58094272,103068840,320117872,108194396,1481844]⟩,⟨[price1fr0,price1fr1,price1fr18,price1fr29,price1fr3,price1fr5,price1fr6,price1fr99,price1fr24,price1fr85,price1fr86,price1fr27,price1fr40,price1fr58,price1fr100,price1fr101,price1fr28],[18,83521278,8223462,120646890,52370568,40855140,844246,388402682,105687122,38650815,3189024,6809184,82577540,190028902,269812282,18006430,3601286]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr114,price1fr3,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr116,price1fr16,price1fr117,price1fr118],[1,456859,177168,13574419,2131351,4985999,2909476,2269730,246974,3601286,7839598,16428668,4640071,13784997,378288,8589070]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr116,price1fr16,price1fr125,price1fr126,price1fr118],[12,5482308,2126016,162893028,25576212,14969716,19943996,27236760,2963688,43215432,14299192,117368032,55680852,205307956,4985999,4539456,123012836]⟩,⟨[price1fr112,price1fr113,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr116,price1fr128,price1fr129,price1fr130,price1fr14,price1fr126],[12,2126016,80597908,148589048,14969716,19943996,27236760,2963688,43215432,14299192,117368032,55680852,40717716,82295120,(-4985999),5482308,4539456]⟩,⟨[price1fr112,price1fr1,price1fr2,price1fr3,price1fr13,price1fr6,price1fr35,price1fr31,price1fr151,price1fr9,price1fr140,price1fr152,price1fr153,price1fr154,price1fr155,price1fr58,price1fr156],[1,4640071,14320572,2909476,2269730,246974,12189221,3601286,650,1385198,(-4985999),8033214,456859,177168,378288,16428668,4985999]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr20,price1fr124,price1fr13,price1fr6,price1fr35,price1fr31,price1fr99,price1fr140,price1fr157,price1fr152,price1fr153,price1fr154,price1fr155,price1fr158],[3,13920213,38616340,19631588,8728428,6809190,740922,2106917,10803858,4159494,6658353,8500970,24099642,1370577,531504,1134864,40889691]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr140,price1fr152,price1fr153,price1fr154,price1fr155,price1fr102,price1fr88,price1fr161],[3,13920213,9970048,37147262,3742429,4985999,6809190,740922,10803858,(-4985999),24099642,1370577,531504,1134864,29342008,25767210,30753209]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr29,price1fr43,price1fr3,price1fr13,price1fr6,price1fr7,price1fr152,price1fr196,price1fr15,price1fr138,price1fr197,price1fr198,price1fr88,price1fr199],[4,18560284,1827436,54297676,65714672,11637904,9078920,987896,14405144,32132856,(-4985999),708672,1513152,128540352,54300276,34356280,19943996]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr152,price1fr196,price1fr15,price1fr138,price1fr206,price1fr58,price1fr88,price1fr89],[12,55680852,5482308,162893028,148589048,14969716,19943996,27236760,2963688,96398568,(-4985999),2126016,4539456,123012836,117368032,103068840,43215432]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr43,price1fr21,price1fr3,price1fr5,price1fr22,price1fr23,price1fr24,price1fr10,price1fr11,price1fr25,price1fr26,price1fr27,price1fr28],[6,90000000120,262216788,95005356,400324506,1609613498,692537874,90000060000,26866996,633111716,507970744,1030235774,5969792434,4596404810,(-2008437595),233962224,121248944]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr8,price1fr115,price1fr32,price1fr24,price1fr10,price1fr33,price1fr27,price1fr34],[3,45000000060,131108394,47502678,1419039925,346268937,45000030000,2965587726,498776736,1922785077,2595187689,24685990,2965566666,1104988668,(-1359363913),116981112,2965587726]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr78,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr31,price1fr10,price1fr36,price1fr264,price1fr33,price1fr27,price1fr38],[2,30000000040,87405596,31668452,246830191,729916126,230845958,30000020000,246859900,602103420,125390244,736659112,2100444685,370333599,(-494264621),77987408,24685990]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr8,price1fr115,price1fr24,price1fr10,price1fr36,price1fr33,price1fr27,price1fr39],[2,30000000040,87405596,31668452,1593911736,230845958,30000020000,740579700,727493664,2094315104,370216392,370275810,1724098712,495899084,(-494264621),77987408,24685990]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr40,price1fr3,price1fr5,price1fr7,price1fr31,price1fr9,price1fr10,price1fr36,price1fr33,price1fr27,price1fr41,price1fr42],[4,60000000080,174811192,63336904,1459716674,56160,461691916,60000040000,1450952791,4034537,59418,1720034466,3460453328,(-988529242),155974816,740551620,49371980]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr29,price1fr3,price1fr5,price1fr30,price1fr7,price1fr31,price1fr9,price1fr24,price1fr33,price1fr27,price1fr52,price1fr58,price1fr53],[1,15000000020,43702798,15834226,307375646,115422979,15000010000,987439600,240316882,123429950,615189456,372571701,(-308574875),38993704,12342995,2217672196,245770258]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr29,price1fr3,price1fr5,price1fr31,price1fr24,price1fr26,price1fr27,price1fr37,price1fr54,price1fr58,price1fr55,price1fr56,price1fr57],[135,2025000002700,5899877730,2137620510,50906927254,15582102165,2025001350000,58188331530,111794390571,1077561695,5264150040,9082509210,646537017,237888535524,3448197424,234898899090,8305057656]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr3,price1fr5,price1fr7,price1fr35,price1fr8,price1fr9,price1fr26,price1fr27,price1fr54,price1fr58,price1fr55,price1fr56,price1fr67],[545,8175000010900,23818024910,8629653170,62905523555,8175005450000,198242023440,119638869605,122868448275,592685347295,(-58104099370),21251568680,2842136716,1411682923865,2589863706,254534765290,188522981690]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr3,price1fr5,price1fr31,price1fr24,price1fr26,price1fr27,price1fr37,price1fr58,price1fr55,price1fr56,price1fr68,price1fr69,price1fr70],[98,1470000001960,4282874204,1551754148,11311451942,1470000980000,42240418444,117444899629,15526574615,3821382992,6593228908,136399002277,3105314923,234810220696,46579723845,6896717749,101838058492]⟩]
private theorem price1frk8:FQ.allOk 16 price1frc8=true:=by decide +kernel
@[reducible] private noncomputable def price1frc9:List FQ.C:=[⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr3,price1fr5,price1fr7,price1fr79,price1fr26,price1fr27,price1fr54,price1fr102,price1fr265,price1fr88,price1fr104,price1fr266],[150,2250000003000,6555419700,2375133900,161897739514,17313446850,2250001500000,48663538608,245770258,(-35840995285),5849055600,1482793863,388536584550,118623509040,132256646496,196113797385,322152328740]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr19,price1fr2,price1fr3,price1fr5,price1fr30,price1fr7,price1fr8,price1fr115,price1fr24,price1fr10,price1fr36,price1fr33,price1fr27,price1fr77],[2,30000000040,87405596,31668452,2087631536,230845958,30000020000,1728019300,727493664,2094315104,1357655992,1357715410,1230378912,2179284,(-494264621),77987408,24685990]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr2,price1fr44,price1fr4,price1fr5,price1fr7,price1fr22,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96],[3,45000000060,131108394,3996497364,996795306,420086395,766355332,45000030000,1091240496,74057970,1447633882,47502678,116981112,4705310363,2586148068,6334716950,3204387460]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr2,price1fr44,price1fr4,price1fr5,price1fr7,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96,price1fr97],[3,45000000060,131108394,3885410409,2181722826,271970455,618239392,45000030000,1091240496,1447633882,47502678,116981112,5297774123,2586148068,7519644470,3204387460,37028985]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr2,price1fr44,price1fr4,price1fr5,price1fr7,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96,price1fr54],[2,30000000040,87405596,2590273606,1207621984,263600270,494446228,30000020000,727493664,1109090863,31668452,77987408,3202702882,1724098712,5424529480,1724825140,24685990]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr2,price1fr44,price1fr4,price1fr5,price1fr7,price1fr85,price1fr86,price1fr27,price1fr58,price1fr88,price1fr95,price1fr96,price1fr98],[3,45000000060,131108394,3885410409,1441143126,518830355,865099292,45000030000,1091240496,1694493782,47502678,116981112,4310334523,2586148068,8013364270,2710667660,37028985]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr3,price1fr5,price1fr6,price1fr99,price1fr24,price1fr85,price1fr86,price1fr27,price1fr40,price1fr58,price1fr100,price1fr101,price1fr28],[3,45000000060,131108394,2517267135,346268937,45000030000,13433498,6495555274,1250165839,646537017,47502678,116981112,1373658628,6520565852,4515651926,303122360,60624472]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr29,price1fr3,price1fr5,price1fr6,price1fr105,price1fr273,price1fr24,price1fr274,price1fr275,price1fr86,price1fr27,price1fr276,price1fr58,price1fr277],[3,45000000060,131108394,2517267135,346268937,45000030000,13433498,1070536268,303122360,1250165839,6495555274,646537017,47502678,116981112,5121896646,6217443492,60624472]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr2,price1fr114,price1fr3,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr116,price1fr16,price1fr254,price1fr117,price1fr118],[1,43702798,15834226,1130222034,494809442,115422979,15000010000,24685990,363746832,989576854,1851626210,15000000020,15916887305,738617687,38993704,862049356]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr116,price1fr16,price1fr254,price1fr125,price1fr126,price1fr118],[6,262216788,95005356,6484251194,297081010,989618884,90000060000,148115940,2182480992,1978985588,7151281724,90000000120,97480561598,4431706122,247404721,233962224,6161915020]⟩,⟨[price1fr278,price1fr113,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr31,price1fr115,price1fr116,price1fr16,price1fr254,price1fr129,price1fr130,price1fr14,price1fr126],[6,95005356,18808081234,297081010,989618884,90000060000,148115940,91016276,2091464716,989366704,90000000120,85156731558,10593621142,6161915020,(-247404721),262216788,233962224]⟩,⟨[price1fr278,price1fr1,price1fr2,price1fr21,price1fr3,price1fr13,price1fr6,price1fr7,price1fr151,price1fr254,price1fr140,price1fr157,price1fr173,price1fr152,price1fr153,price1fr154,price1fr155],[3,45000000060,4683740136,63045,346268937,45000030000,74057970,1091240496,1293074034,2215853061,(-1484428326),494809442,1787820431,2421634281,131108394,47502678,116981112]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr78,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr152,price1fr196,price1fr15,price1fr138,price1fr211,price1fr58,price1fr88,price1fr89],[6,90000000120,262216788,10593621142,8214460092,297081010,989618884,90000060000,148115940,4843268562,(-247404721),95005356,233962224,6161915020,11582987846,5172296136,2182480992]⟩]
private theorem price1frk9:FQ.allOk 16 price1frc9=true:=by decide +kernel
@[reducible] private noncomputable def price1frc10:List FQ.C:=[⟨[price1fr0,price1fr1,price1fr18,price1fr20,price1fr44,price1fr4,price1fr5,price1fr6,price1fr7,price1fr91,price1fr24,price1fr86,price1fr27,price1fr87,price1fr88,price1fr92,price1fr93,price1fr94],[3,13920213,1370577,60075373,14872867,23601295,6809190,740922,10803858,32244593,14956197,531504,1134864,25767210,25767210,32244593,32244593,88090481]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr116,price1fr16,price1fr121,price1fr122,price1fr123],[20,9137180,3543360,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,92801420,178162812,12192141,7565760,123012836]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr116,price1fr16,price1fr127,price1fr126,price1fr123],[20,9137180,3543360,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,92801420,178162812,12192141,7565760,123012836]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr3,price1fr13,price1fr7,price1fr131,price1fr8,price1fr115,price1fr132,price1fr116,price1fr128,price1fr129,price1fr133,price1fr134,price1fr126],[4,1827436,708672,36477656,32200904,11637904,9078920,14405144,987896,33334184,64726776,987896,18560284,13572572,16832124,31798748,6961791,1513152]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr16,price1fr140,price1fr14,price1fr136,price1fr141,price1fr138,price1fr142],[6,27840426,81446514,12788106,7484858,9971998,13618380,1481844,21607716,7149596,58684016,74813552,(-9971998),2741154,1063008,30753209,2269728,30753209]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr16,price1fr140,price1fr146,price1fr144,price1fr15,price1fr145,price1fr142],[6,27840426,81446514,12788106,7484858,9971998,13618380,1481844,21607716,7149596,58684016,74813552,(-9971998),30753209,2741154,1063008,2269728,30753209]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr115,price1fr16,price1fr140,price1fr150,price1fr144,price1fr148,price1fr149,price1fr142],[6,27840426,81446514,12788106,7484858,9971998,13618380,1481844,21607716,7149596,58684016,74813552,(-9971998),30753209,2741154,1063008,2269728,30753209]⟩,⟨[price1fr112,price1fr29,price1fr2,price1fr43,price1fr3,price1fr124,price1fr13,price1fr6,price1fr31,price1fr115,price1fr116,price1fr140,price1fr167,price1fr168,price1fr165,price1fr169,price1fr142,price1fr170],[6,81446514,63153134,50365028,7484858,9971998,13618380,1481844,21607716,8318988,27840426,(-9971998),2741154,1063008,13015614,2269728,30753209,22409591]⟩,⟨[price1fr112,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr31,price1fr9,price1fr140,price1fr173,price1fr168,price1fr165,price1fr169,price1fr174,price1fr175,price1fr176],[6,49282104,42130114,7484858,9971998,13618380,1481844,11922711,9685005,32164410,(-9971998),29342008,1063008,13015614,2269728,2741154,5602464,(-27840426)]⟩,⟨[price1fr112,price1fr2,price1fr3,price1fr13,price1fr6,price1fr35,price1fr31,price1fr151,price1fr9,price1fr140,price1fr168,price1fr169,price1fr174,price1fr175,price1fr177,price1fr178,price1fr58,price1fr156],[3,42961716,8728428,6809190,740922,36567663,10803858,1950,4155594,(-14957997),531504,1134864,1370577,2801232,(-1867736),4640071,49286004,14957997]⟩,⟨[price1fr112,price1fr29,price1fr20,price1fr124,price1fr13,price1fr6,price1fr35,price1fr31,price1fr99,price1fr140,price1fr157,price1fr168,price1fr169,price1fr174,price1fr175,price1fr177,price1fr178,price1fr158],[3,38616340,19631588,8728428,6809190,740922,2106917,10803858,4159494,6658353,8500970,531504,1134864,1370577,2801232,(-1867736),4640071,40889691]⟩,⟨[price1fr112,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr140,price1fr168,price1fr169,price1fr174,price1fr175,price1fr177,price1fr178,price1fr102,price1fr88,price1fr161],[3,9970048,37147262,3742429,4985999,6809190,740922,10803858,(-4985999),531504,1134864,1370577,2801232,(-1867736),4640071,29342008,25767210,30753209]⟩,⟨[price1fr112,price1fr29,price1fr2,price1fr3,price1fr124,price1fr13,price1fr6,price1fr7,price1fr31,price1fr9,price1fr116,price1fr140,price1fr173,price1fr168,price1fr169,price1fr174,price1fr175,price1fr179],[6,49282104,42130114,7484858,9971998,13618380,1481844,11922711,9685005,32164410,14824812,(-9971998),29342008,1063008,2269728,2741154,5602464,13015614]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr20,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr16,price1fr186,price1fr187,price1fr188,price1fr189,price1fr14,price1fr126],[4,18560284,708672,35681780,16619104,25593888,9078920,987896,9032292,5372852,7870192,20839320,18615896,9417604,(-26486088),4321949,1827436,1513152]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr113,price1fr29,price1fr2,price1fr20,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr16,price1fr186,price1fr188,price1fr190,price1fr145],[20,92801420,9137180,3543360,197244108,75340832,17172292,90299024,45394600,4939480,59287866,12737854,48768564,85361392,74244272,(-123012836),12192141,7565760]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr20,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr16,price1fr186,price1fr188,price1fr191,price1fr14,price1fr136,price1fr192],[20,92801420,197244108,75340832,17172292,90299024,45394600,4939480,59287866,12737854,48768564,85361392,74244272,(-123012836),12192141,9137180,3543360,7565760]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr2,price1fr3,price1fr13,price1fr6,price1fr7,price1fr209,price1fr152,price1fr196,price1fr15,price1fr138,price1fr206,price1fr58,price1fr88,price1fr210,price1fr211],[4,18560284,1827436,62825680,11637904,9078920,987896,14405144,19943996,72020848,(-4985999),708672,1513152,19946596,65714672,34356280,19943996,54297676]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr29,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr16,price1fr209,price1fr196,price1fr15,price1fr138,price1fr58,price1fr88,price1fr212],[20,92801420,9137180,271488380,149585104,16054752,74244272,45394600,4939480,72025720,85361392,(-123012836),12192141,3543360,7565760,31596272,171781400,123012836]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr29,price1fr2,price1fr20,price1fr44,price1fr124,price1fr13,price1fr7,price1fr131,price1fr16,price1fr209,price1fr196,price1fr15,price1fr138,price1fr88,price1fr213],[4,18560284,1827436,309214412,13027956,188620324,83933924,95571828,9078920,14405144,987896,221795984,(-126964420),40824123,708672,1513152,34356280,127952316]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr29,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr105,price1fr16,price1fr209,price1fr196,price1fr15,price1fr138,price1fr58,price1fr89,price1fr214],[20,92801420,9137180,271488380,149585104,16054752,74244272,45394600,4939480,171781400,85361392,(-123012836),12192141,3543360,7565760,31596272,72025720,123012836]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr29,price1fr2,price1fr3,price1fr13,price1fr6,price1fr7,price1fr209,price1fr152,price1fr196,price1fr15,price1fr138,price1fr102,price1fr221,price1fr88,price1fr222],[4,18560284,1827436,54297676,62825680,11637904,9078920,987896,14405144,19943996,72020848,(-4985999),708672,1513152,65714672,19943996,34356280,74244272]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr43,price1fr3,price1fr13,price1fr131,price1fr115,price1fr132,price1fr223,price1fr209,price1fr224,price1fr152,price1fr225,price1fr14,price1fr126,price1fr226],[324,1503383004,57402432,2315491544,1392193696,942670224,735392520,15196428,148366248,662086984,1743308044,4907149316,780060376,5443827792,(-1082490255),148022316,122565312,64823148]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr13,price1fr31,price1fr231,price1fr188,price1fr152,price1fr232,price1fr14,price1fr126,price1fr37,price1fr233,price1fr234,price1fr235,price1fr58,price1fr236,price1fr237],[7,32480497,1240176,15888110,30061745,25378148,93714359,142148624,(-25662546),3198013,2648016,4852743,8935825,864409,51771135,106064851,33171831,20366332]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr238,price1fr239,price1fr235,price1fr58,price1fr240],[4,18560284,708672,29820356,53717768,9078920,17178140,22320698,76774252,(-9925479),1827436,1513152,2772996,17381218,493948,41858538,65714672,42079864]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr119,price1fr3,price1fr13,price1fr31,price1fr188,price1fr152,price1fr232,price1fr14,price1fr126,price1fr37,price1fr234,price1fr58,price1fr241,price1fr242],[84,389765964,14882112,1140251196,46612540,244395984,190657320,360740940,267515860,1209821696,(-66878965),38376156,31776192,58232916,31412840,1380008112,1407821656,42079864]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr2,price1fr119,price1fr3,price1fr13,price1fr31,price1fr16,price1fr188,price1fr232,price1fr14,price1fr126,price1fr37,price1fr58,price1fr241,price1fr243],[4,18560284,708672,54297676,62825680,17178140,11637904,9078920,17178140,2223424,(-17178140),4294535,1827436,1513152,2772996,65714672,37122136,987896]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr2,price1fr3,price1fr13,price1fr7,price1fr209,price1fr224,price1fr152,price1fr225,price1fr14,price1fr126,price1fr239,price1fr102,price1fr221,price1fr88],[4,18560284,708672,54297676,10745800,11637904,9078920,14405144,8367852,31334064,48868560,(-9925479),1827436,1513152,493948,(-59621584),3428372,34356280]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr2,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr250,price1fr58,price1fr241,price1fr242],[8,37120568,1417344,177307912,122215732,23275808,18157840,34356280,(-17178140),29909432,12883605,3654872,3026304,5545992,1717814,165785624,160134972,1459836]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr29,price1fr20,price1fr3,price1fr13,price1fr31,price1fr254,price1fr231,price1fr188,price1fr152,price1fr232,price1fr14,price1fr126,price1fr37,price1fr255,price1fr256],[12,55680852,2126016,91139788,46315140,34913712,27236760,51534420,243459156,123232916,311085228,225637360,(-44594877),5482308,4539456,8318988,73431960,2963688]⟩,⟨[price1fr112,price1fr1,price1fr113,price1fr20,price1fr43,price1fr3,price1fr13,price1fr31,price1fr254,price1fr231,price1fr188,price1fr152,price1fr232,price1fr14,price1fr126,price1fr37,price1fr255,price1fr256],[12,55680852,2126016,46315140,91139788,34913712,27236760,51534420,152319368,123232916,311085228,225637360,(-44594877),5482308,4539456,8318988,73431960,2963688]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr113,price1fr29,price1fr20,price1fr43,price1fr3,price1fr13,price1fr131,price1fr31,price1fr132,price1fr223,price1fr209,price1fr224,price1fr152,price1fr257,price1fr126],[4,18560284,1827436,708672,51984328,51325244,458612,11637904,9078920,987896,14405144,1848664,1325452,3115588,28683160,33062224,6961791,1513152]⟩,⟨[price1fr112,price1fr1,price1fr86,price1fr113,price1fr29,price1fr20,price1fr43,price1fr3,price1fr13,price1fr131,price1fr31,price1fr132,price1fr223,price1fr209,price1fr224,price1fr152,price1fr126,price1fr258],[4,18560284,1827436,708672,51984328,51325244,458612,11637904,9078920,987896,14405144,1848664,1325452,3115588,28683160,33062224,1513152,6961791]⟩]
private theorem price1frk10:FQ.allOk 17 price1frc10=true:=by decide +kernel
@[reducible] private noncomputable def price1frc11:List FQ.C:=[⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr231,price1fr186,price1fr188,price1fr259,price1fr260,price1fr176,price1fr261],[14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,(-48536532),13634539,(-79196642),(-64960994),5296032]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr231,price1fr186,price1fr188,price1fr259,price1fr177,price1fr178,price1fr261],[42,19188078,7441056,443198934,255478044,87213966,95328660,10372908,132232050,19021962,107565672,22220685,104705979,(-145609596),40903617,(-172628932),64960994,15888096]⟩,⟨[price1fr112,price1fr86,price1fr113,price1fr29,price1fr2,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr231,price1fr186,price1fr188,price1fr259,price1fr262,price1fr179,price1fr261],[14,6396026,2480352,147732978,85159348,29071322,31776220,3457636,44077350,6340654,35855224,7406895,34901993,(-48536532),13634539,14235648,64960994,5296032]⟩,⟨[price1fr263,price1fr1,price1fr18,price1fr114,price1fr4,price1fr5,price1fr6,price1fr7,price1fr91,price1fr24,price1fr86,price1fr27,price1fr87,price1fr58,price1fr88,price1fr92,price1fr93,price1fr94],[1,15000000020,43702798,2012419609,115422979,15000010000,24685990,363746832,1748456125,494802422,15834226,38993704,862049356,1633749559,862049356,1748456125,1748456125,3612335229]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr8,price1fr23,price1fr116,price1fr16,price1fr254,price1fr121,price1fr122,price1fr123],[2,87405596,31668452,2983005734,491799768,509821338,740667296,30000020000,49371980,727493664,497650996,740583236,30000000040,30850343194,1477235374,122928927,77987408,1232383004]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr8,price1fr23,price1fr116,price1fr16,price1fr254,price1fr127,price1fr126,price1fr123],[2,87405596,31668452,2983005734,491799768,509821338,740667296,30000020000,49371980,727493664,497650996,740583236,30000000040,30850343194,1477235374,122928927,77987408,1232383004]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr2,price1fr3,price1fr13,price1fr7,price1fr131,price1fr8,price1fr115,price1fr132,price1fr116,price1fr16,price1fr254,price1fr129,price1fr133,price1fr134,price1fr126],[2,87405596,31668452,5019613056,230845958,30000020000,727493664,49371980,501914896,2077897668,49371980,30000000040,28385577186,3053218146,1526610792,1582082644,346148681,77987408]⟩,⟨[price1fr278,price1fr1,price1fr29,price1fr2,price1fr3,price1fr13,price1fr6,price1fr31,price1fr115,price1fr16,price1fr254,price1fr140,price1fr157,price1fr14,price1fr136,price1fr141,price1fr138,price1fr142],[3,45000000060,3171973786,6067830446,346268937,45000030000,74057970,1091240496,403667076,3740280739,5387826847,(-1484428326),494809442,131108394,47502678,1540478755,116981112,1540478755]⟩,⟨[price1fr278,price1fr1,price1fr29,price1fr2,price1fr3,price1fr13,price1fr6,price1fr31,price1fr115,price1fr16,price1fr254,price1fr140,price1fr157,price1fr146,price1fr144,price1fr15,price1fr145,price1fr142],[3,45000000060,3171973786,6067830446,346268937,45000030000,74057970,1091240496,403667076,3740280739,5387826847,(-1484428326),494809442,1540478755,131108394,47502678,116981112,1540478755]⟩,⟨[price1fr278,price1fr1,price1fr29,price1fr2,price1fr3,price1fr13,price1fr6,price1fr31,price1fr115,price1fr16,price1fr254,price1fr140,price1fr157,price1fr150,price1fr144,price1fr148,price1fr149,price1fr142],[3,45000000060,3171973786,6067830446,346268937,45000030000,74057970,1091240496,403667076,3740280739,5387826847,(-1484428326),494809442,1540478755,131108394,47502678,116981112,1540478755]⟩,⟨[price1fr278,price1fr78,price1fr2,price1fr3,price1fr13,price1fr6,price1fr31,price1fr151,price1fr116,price1fr254,price1fr140,price1fr157,price1fr173,price1fr167,price1fr168,price1fr165,price1fr169,price1fr142],[3,532313898,4417520142,346268937,45000030000,74057970,1091240496,201833538,45000000060,1683539163,(-1484428326),494809442,2053977380,131108394,47502678,44228658963,116981112,412573296]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr20,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr132,price1fr16,price1fr254,price1fr280,price1fr209,price1fr130,price1fr14,price1fr126],[6,90000000120,95005356,14898925107,4512469748,5205007622,90000060000,148115940,2182480992,10393659501,5188651879,5534035196,4431706122,7457514335,(-5188651879),1860289648,262216788,233962224]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr113,price1fr78,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr132,price1fr16,price1fr254,price1fr209,price1fr281,price1fr145],[2,30000000040,87405596,31668452,491799768,2491205966,509821338,740667296,30000020000,49371980,727493664,1973050300,1232383004,850343154,985435606,(-1232383004),122928927,77987408]⟩,⟨[price1fr278,price1fr1,price1fr78,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr132,price1fr16,price1fr254,price1fr209,price1fr282,price1fr14,price1fr136,price1fr192],[2,30000000040,491799768,2491205966,509821338,740667296,30000020000,49371980,727493664,1973050300,1232383004,850343154,985435606,(-1232383004),122928927,87405596,31668452,77987408]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr8,price1fr23,price1fr16,price1fr186,price1fr188,price1fr283,price1fr15,price1fr138,price1fr284],[16,240000000320,699244768,9900409612,10158722116,5811198424,240000160000,394975840,5819949312,3638788136,5810525944,24700779636,3097145678,(-18808081234),2474934283,253347616,623899264,14915028670]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr78,price1fr2,price1fr3,price1fr13,price1fr6,price1fr7,price1fr209,price1fr152,price1fr196,price1fr15,price1fr138,price1fr211,price1fr58,price1fr88,price1fr210],[2,30000000040,87405596,5180571854,3496926290,230845958,30000020000,49371980,727493664,989618884,3593660622,(-247404721),31668452,77987408,3703336480,5180487794,1724098712,989618884]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr78,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr16,price1fr209,price1fr196,price1fr15,price1fr138,price1fr58,price1fr88,price1fr212],[2,30000000040,87405596,1477235374,1505770360,509821338,740667296,30000020000,49371980,727493664,850343154,(-1232383004),122928927,31668452,77987408,2217818610,1724098712,1232383004]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr29,price1fr2,price1fr20,price1fr44,price1fr124,price1fr13,price1fr7,price1fr131,price1fr16,price1fr209,price1fr196,price1fr15,price1fr138,price1fr88,price1fr213],[2,30000000040,87405596,11290942486,664530204,7544417958,4552574210,4783420168,30000020000,727493664,49371980,11104383026,(-6359402940),2045561403,31668452,77987408,1724098712,6408774920]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr78,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr105,price1fr16,price1fr209,price1fr196,price1fr15,price1fr138,price1fr58,price1fr89,price1fr214],[2,30000000040,87405596,1477235374,1505770360,509821338,740667296,30000020000,49371980,1724098712,850343154,(-1232383004),122928927,31668452,77987408,2217818610,727493664,1232383004]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr2,price1fr3,price1fr13,price1fr6,price1fr7,price1fr254,price1fr209,price1fr152,price1fr196,price1fr15,price1fr138,price1fr211,price1fr102,price1fr221,price1fr88],[2,30000000040,87405596,8677498144,230845958,30000020000,49371980,727493664,5180571854,989618884,3593660622,(-247404721),31668452,77987408,3703336480,(-84060),989618884,1724098712]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr2,price1fr3,price1fr13,price1fr131,price1fr115,price1fr132,price1fr254,price1fr223,price1fr209,price1fr224,price1fr152,price1fr225,price1fr14,price1fr126,price1fr226],[162,2430000003240,2565144612,183563241624,18698522598,2430001620000,725408892,6866674608,33349368728,224342565770,87592484144,246522100036,38765225552,273442514670,(-54227815065),7079853276,6316980048,3273721488]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr288,price1fr239,price1fr289,price1fr290,price1fr58,price1fr236],[4,60000000080,63336904,461691916,60000040000,1724098712,2953834510,9136514728,(-1353487305),174811192,155974816,269111384,2460114710,49371980,7874700168,12795572702,7900860878,1459832252]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr29,price1fr119,price1fr3,price1fr13,price1fr31,price1fr152,price1fr14,price1fr126,price1fr37,price1fr234,price1fr289,price1fr58,price1fr242,price1fr241],[42,630000000840,665037492,2710509994,17484631450,4847765118,630000420000,18103036476,33902879934,1835517516,1637735568,2825669532,1748463145,33732452848,108790243674,2460114710,90720522364]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr119,price1fr3,price1fr13,price1fr31,price1fr188,price1fr152,price1fr232,price1fr14,price1fr126,price1fr37,price1fr233,price1fr289,price1fr290,price1fr58,price1fr243],[2,30000000040,31668452,2507307406,230845958,30000020000,862049356,(-758844261),96734332,(-247404721),87405596,77987408,134555692,1748463145,4974161664,3432108709,3432024649,49371980]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr78,price1fr2,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr239,price1fr295,price1fr58,price1fr210],[2,30000000040,31668452,6168011454,2460114710,230845958,30000020000,862049356,1977058484,5568539822,(-494264621),87405596,77987408,134555692,24685990,4690776080,5180487794,1730198584]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr3,price1fr13,price1fr31,price1fr254,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr238,price1fr295,price1fr58,price1fr297,price1fr298],[62,930000001240,981722012,7156224698,930000620000,26723530036,32258752906,99067347402,248181803278,(-41160848231),2709573476,2417609648,4171226452,65576045522,52040501834,128336368708,3349130188,5167728996]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr78,price1fr2,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr238,price1fr58,price1fr212,price1fr299],[6,90000000120,95005356,728369642,10490778870,692537874,90000060000,2586148068,(-734479828),3374308906,(-742214163),262216788,233962224,403667076,3703336480,15541463382,4437816308,148115940]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr2,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr238,price1fr295,price1fr58,price1fr213,price1fr300],[6,90000000120,95005356,12795572702,692537874,90000060000,2586148068,3335877576,11515023714,(-1482793863),262216788,233962224,403667076,5302912162,6286434612,18249077668,1226454886,74057970]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr2,price1fr3,price1fr13,price1fr7,price1fr254,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr239,price1fr295,price1fr102,price1fr221,price1fr88],[2,30000000040,31668452,8628126164,230845958,30000020000,727493664,6168011454,1977058484,5568539822,(-494264621),87405596,77987408,24685990,4690776080,(-987523660),1730198584,1724098712]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr29,price1fr2,price1fr3,price1fr13,price1fr31,price1fr209,price1fr152,price1fr225,price1fr14,price1fr126,price1fr37,price1fr250,price1fr58,price1fr241,price1fr242],[20,300000000400,316684520,2468633380,34107213544,2308459580,300000200000,8620493560,(-4310246780),7523734980,3232685085,874055960,779874080,1345556920,431024678,60425371500,40067916300,368329556]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr2,price1fr119,price1fr3,price1fr13,price1fr31,price1fr16,price1fr188,price1fr232,price1fr14,price1fr126,price1fr37,price1fr301,price1fr58,price1fr241,price1fr243],[16,240000000320,253347616,39793293312,3941924100,1846767664,240000160000,6896394848,6786348360,(-9850865596),3939951773,699244768,623899264,1076445536,5908941496,47352843848,23676758164,394975840]⟩,⟨[price1fr278,price1fr1,price1fr113,price1fr78,price1fr2,price1fr3,price1fr13,price1fr31,price1fr254,price1fr231,price1fr188,price1fr152,price1fr232,price1fr14,price1fr126,price1fr37,price1fr255,price1fr256],[2,30000000040,31668452,1557284228,1474766896,230845958,30000020000,862049356,5180487794,2055278536,5182316596,3757941902,(-741124521),87405596,77987408,134555692,1230378912,49371980]⟩]
private theorem price1frk11:FQ.allOk 17 price1frc11=true:=by decide +kernel
@[reducible] private noncomputable def price1frc12:List FQ.C:=[⟨[price1fr278,price1fr1,price1fr86,price1fr113,price1fr78,price1fr2,price1fr3,price1fr13,price1fr7,price1fr131,price1fr31,price1fr132,price1fr223,price1fr209,price1fr224,price1fr152,price1fr257,price1fr126],[42,630000000840,1835517516,665037492,35373039460,5144575524,4847765118,630000420000,3118520931,1036811580,12158846013,3962793642,3314285026,7016873016,26206862508,34679485862,7269122301,1637735568]⟩,⟨[price1fr278,price1fr1,price1fr86,price1fr113,price1fr78,price1fr2,price1fr3,price1fr13,price1fr7,price1fr131,price1fr31,price1fr132,price1fr223,price1fr209,price1fr224,price1fr152,price1fr126,price1fr258],[42,630000000840,1835517516,665037492,35373039460,5144575524,4847765118,630000420000,3118520931,1036811580,12158846013,3962793642,3314285026,7016873016,26206862508,34679485862,1637735568,7269122301]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr78,price1fr2,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr254,price1fr186,price1fr188,price1fr259,price1fr260,price1fr176,price1fr261],[2,87405596,31668452,819610240,2491205966,758772926,30000020000,49371980,480088943,247404721,409763090,1152434576,494809442,(-904572532),409763090,(-30194722250),(-30000000040),77987408]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr78,price1fr2,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr254,price1fr186,price1fr188,price1fr259,price1fr177,price1fr178,price1fr261],[6,262216788,95005356,2458830720,7473617898,2276318778,90000060000,148115940,1440266829,742214163,1229289270,3457303728,1484428326,(-2713717596),1229289270,(-60584166710),30000000040,233962224]⟩,⟨[price1fr278,price1fr86,price1fr113,price1fr78,price1fr2,price1fr44,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr254,price1fr186,price1fr188,price1fr259,price1fr262,price1fr179,price1fr261],[2,87405596,31668452,819610240,2491205966,758772926,30000020000,49371980,480088943,247404721,409763090,1152434576,494809442,(-904572532),409763090,194722210,30000000040,77987408]⟩]
private theorem price1frk12:FQ.allOk 17 price1frc12=true:=by decide +kernel
@[reducible] private noncomputable def price1frc13:List FQ.C:=[⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr16,price1fr135,price1fr14,price1fr136,price1fr137,price1fr138,price1fr139],[20,92801420,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,85361392,48768564,9137180,3543360,30753209,7565760,30753209]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr16,price1fr135,price1fr143,price1fr144,price1fr15,price1fr145,price1fr139],[20,92801420,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,85361392,48768564,30753209,9137180,3543360,7565760,30753209]⟩,⟨[price1fr112,price1fr1,price1fr29,price1fr2,price1fr119,price1fr44,price1fr120,price1fr13,price1fr6,price1fr7,price1fr31,price1fr23,price1fr16,price1fr135,price1fr147,price1fr144,price1fr148,price1fr149,price1fr139],[20,92801420,271488380,149585104,91416564,16054752,74244272,45394600,4939480,33529428,38496292,31596272,85361392,48768564,30753209,9137180,3543360,7565760,30753209]⟩,⟨[price1fr112,price1fr29,price1fr2,price1fr20,price1fr119,price1fr3,price1fr120,price1fr13,price1fr6,price1fr7,price1fr23,price1fr9,price1fr116,price1fr162,price1fr163,price1fr164,price1fr165,price1fr166,price1fr139],[2,25188072,13341251,344218,6052366,832953,4985999,4539460,493948,7202572,5072458,1960766,9280142,2046275,913718,354336,15463362,756576,2781206]⟩,⟨[price1fr278,price1fr1,price1fr2,price1fr119,price1fr3,price1fr13,price1fr6,price1fr7,price1fr8,price1fr23,price1fr16,price1fr254,price1fr135,price1fr162,price1fr14,price1fr136,price1fr137,price1fr138,price1fr139],[2,30000000040,2752159776,491799768,230845958,30000020000,49371980,727493664,497650996,740583236,850343154,1477235374,(-989618884),740667296,87405596,31668452,308095751,77987408,308095751]⟩,⟨[price1fr278,price1fr1,price1fr2,price1fr119,price1fr3,price1fr13,price1fr6,price1fr7,price1fr8,price1fr23,price1fr16,price1fr254,price1fr135,price1fr162,price1fr143,price1fr144,price1fr15,price1fr145,price1fr139],[2,30000000040,2752159776,491799768,230845958,30000020000,49371980,727493664,497650996,740583236,850343154,1477235374,(-989618884),740667296,308095751,87405596,31668452,77987408,308095751]⟩,⟨[price1fr278,price1fr1,price1fr2,price1fr119,price1fr3,price1fr13,price1fr6,price1fr7,price1fr8,price1fr23,price1fr16,price1fr254,price1fr135,price1fr162,price1fr147,price1fr144,price1fr148,price1fr149,price1fr139],[2,30000000040,2752159776,491799768,230845958,30000020000,49371980,727493664,497650996,740583236,850343154,1477235374,(-989618884),740667296,308095751,87405596,31668452,77987408,308095751]⟩,⟨[price1fr278,price1fr78,price1fr2,price1fr44,price1fr124,price1fr13,price1fr6,price1fr7,price1fr8,price1fr132,price1fr116,price1fr254,price1fr157,price1fr173,price1fr163,price1fr164,price1fr165,price1fr166,price1fr279],[1,311993658,1245602983,131981742,247404721,15000010000,24685990,363746832,788243828,550097728,15000000020,426624029,100897669,110156290,43702798,15834226,15292984049,38993704,137524432]⟩]
private theorem price1frk13:FQ.allOk 18 price1frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At256x65_0:Rules53 .a 256 ⟨18615896,15706420,-16428668,4985999,8589070,-13574469,0,0,4640071,50,246974,3601286,-8033214,2269730,456859,177168,378288⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 0 d0x0 d1x0
    ·rcases step53 k (71) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d2x0
     ·rcases step53 p (974) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ez z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 1 h.q.he.1 h.q.hv.2 z0x0 d0x3 d1x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x3 d1x0 d2x0 d4x0
       ·rcases step53 p (975) with d5x0|d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 8 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ez z0x0 z0x1 d0x0 d1x0 d2x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 price1frk6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut z0x1 d0x0 d2x0 d3x0 d6x0 d7x0
         ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 1 d4x0 d6x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut ez ezr z0x1 d2x0 d4x0 d5x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.pay.pole.1 ut rb ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pole.1 ut rb ez ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 price1frk3 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 z0x2 d0x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 2 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 14 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 9 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 10 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x1 d2x0 d2x5 ve
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 17 ζ h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 18 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 19 ζ h.q.hc h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos re ut uk hk hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 price1frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 20 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 3 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 7 ζ h.q.he.2 h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 3 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 8 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 9 ζ h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 10 ζ h.q.he.2 h.q.hv.1 h.so h.cz h.pay.pos re ut uk hk hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price1frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 11 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 12 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 4 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d0x0 d1x0
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 5 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (333) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 price1frk3 1 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 6 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price1frk1 1 h.q.he.2 d0x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 price1frk2 0 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price1frk3 2 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases step53 b (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 22 ζ h.q.hc h.q.hX h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 23 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
       ·rcases step53 p (834) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price1frk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 29 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk10 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalA64At256x65_1:Rules53 .a 256 ⟨1863886124,1748463145,-2590243897,494809442,862049356,-1356851778,0,0,15000000020,2095469465,24685990,363746832,-807211427,15000010000,43702798,15834226,38993704⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 13 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 14 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv rb ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d0x2 d0x3
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 0 d0x0 d2x0
     ·rcases step53 k (71) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d0x3 d1x0 d3x0
      ·rcases step53 p (974) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz ut ez z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 30 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.pay.pole.1 re un ue z0x0 z0x1 d0x3 d1x0 d2x0 d3x0 d5x0
        ·rcases step53 p (975) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk8 31 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ez z0x0 z0x1 d0x0 d1x0 d2x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f14 price1frk6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut z0x1 d0x0 d1x0 d3x0 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x1 d0x0 d1x0 d3x0 d5x0 d6x0
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 0 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x3 d1x0 d1x1 d1x5 ve vr
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut rb ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut rb ezr erz z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 price1frk3 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 3 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 z0x2 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 2 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 6 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 21 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d2x3 d2x5 ve
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (31) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f5 price1frk2 1 h.q.he.2 h.q.hv.1 z0x0 d0x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 22 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (32) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 price1frk2 2 z0x0 d0x1 d3x0 ve d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d3x0 d3x5 d4x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 7 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos um av ez kwz z0x0 z0x1 z0x2 d0x0 d1x1 d1x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.pay.pos ut uv ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price1frk7 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 8 ζ h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 4 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 9 ζ h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 5 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 10 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 6 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor un uv av cm hg ie her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 4 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 5 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 8 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 6 ζ h.q.hc h.q.hi h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 un av hg ie hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 9 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 11 ζ h.q.hc h.q.hi h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 ur ie hk hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price1frk13 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs rv lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 10 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut ur cm ie hk hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 11 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 14 ζ h.q.hc h.q.hL h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price1frk9 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pole.1 h.pay.floor hg high.eq wax0 wax1 wax2 d2x0 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 price1frk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (834) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 21 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x3 d1x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 23 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 price1frk4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 price1frk0 0 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 price1frk1 2 ay d3x1 d4x0
        ·rcases step53 p (829) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 25 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 27 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 28 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 price1frk5 7 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 30 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price1frk3 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk11 31 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk12 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk12 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av ie la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price1frk12 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av ie la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At256x65

section UnitLocalA64At512x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At512x65_0:Rules53 .a 512 ⟨1862931600,1748791500,-1642443400,496408000,860750500,-1357098500,0,0,454013300,5000,24691005,362235100,-803183250,222827600,46243500,20390300,37136300⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,z0x0,z0x1,d0x0,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,re,ut,erz,z0x0,z0x1,d0x0,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d1x0]
    ·linarith only[d0x0,d1x0]
    ·rcases step53 k (144) with d2x0|d2x0
     ·rcases step53 p (2009) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d2x0,d3x0]
      ·rcases step53 k (143) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x1,d3x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d2x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,ut,rb,ez,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,rb,ez,ezr,erz,z0x0,z0x1]
  ·rcases splitGap53 h.q.hp (by decide) (63) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,z0x0,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,z0x0,z0x1,z0x2,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,ez,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d3x2,d4x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,z0x0,z0x1,z0x2,d1x1,d2x0,d2x5,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,uk,hs,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,cm,ie,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,uk,hs,xmu,y,d1x0,d1x1,d2x0,d2x1,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,xmu,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·rcases step53 r (358) with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,d2x2]
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (341) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hg,lm,d0x1,d1x0,d2x0]
      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8]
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
end UnitLocalA64At512x65

section UnitLedger65_s6_3_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_3_01:MixRules62 .skip 16 ⟨100004,100004,-93671,25299,52280,-77568,-25783,0,8360,55147,1811,20544,-21221,4,1532,3,1676⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,erz,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,un,av,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.limit,h.pay.pole.1,h.pay.floor,un,rb,ez,ezr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,erz,hz.hw,z0x0,z0x1,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pole.1,un,ue,ay,ezr,z0x0,z0x1,d0x3,d1x0,d2x0]
     ·rcases step53 k (4) with d3x0|d3x0
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,ezr,hz.hw,z0x0,z0x1,d2x0,d4x0]
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·linarith only[h.q.hv.1,ez,erz,z0x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.cz,h.pay.pos,h.pay.pole.1,ut,erz,z0x0,z0x1,d5x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d3x0]
    ·linarith only[d0x0,d1x0]
    ·rcases step53 k (3) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,ut,erz,z0x0,z0x1,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d2x0]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases step53 k (4) with d2x0|d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hr,h.cz,h.pay.pole.1,un,ue,ay,ezr,erz,z0x0,z0x1,d0x3,d2x0,d3x0]
      ·rcases step53 r (0) with d4x0|d4x0
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,un,ezr,hz.hw,z0x0,z0x1,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d2x0,d4x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x3,d1x0,d2x0]
    ·linarith only[d0x0,d1x0]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hr,h.cz,h.pay.pole.1,un,ue,ay,ezr,erz,z0x0,z0x1,d0x3,d2x0]
     ·rcases step53 w (0) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.pay.pole.1,h.oddLimit,ut,ez,erz,z0x0,z0x1,d0x3,d1x0,d2x0,d3x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x3,d1x0,d3x0]
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.pos,av,erz,z0x0,z0x1,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,ez,z0x0,z0x1,d0x0,d1x1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.limit,h.pay.pos,h.pay.pole.1,ut,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.cz,h.pay.pole.1,ut,ez,erz,az,z0x0,z0x1,d1x2,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.limit,h.pay.pole.1,re,ut,ez,ezr,erz,z0x0,z0x1,d0x0,d1x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.cz,h.pay.pos,av,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,av,ez,erz,az,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.floor,ut,rb,ez,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ez,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uk,cm,hg,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,hg,ie,z0x0,z0x1,d0x0,d1x0]
    ·linarith only[h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,cm,gr,z0x0,z0x1,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,gr,her,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,un,uv,av,cm,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,ur,hk,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hL,hX,lmu,g0x0,y,d0x0]
   ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,ut,cm,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·rcases step53 r (14) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (6) with d1x0|d1x0
     ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,hg,la,high.eq,wax0,wax1,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·rcases step53 r (12) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases step53 w (19) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,high.eq,wax0,wax1,wax2,wax3,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,g0x0,wax0,wax1,wax2,wax3,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 k (9) with d1x0|d1x0
     ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0]
     ·rcases step53 i (0) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.q.ha,h.cz,h.pay.pos,un,ut,hg,high.eq,wax0,wax1,wax2,d1x0,d2x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (10) with d2x0|d2x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,un,ut,ie,g0x0,wax0,wax1,wax2,d0x0,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ut,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x5]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.pos,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d1x1]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax0,y7,d1x1,d1x2,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.pole.1,ut,lm,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,y7,d1x1,d1x3]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d0x4,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x5,d1x3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x1]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.cz,h.pay.pole.1,ut,high.eq,high.w2,g0x0,wax1,ge8,d0x1,d0x2,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.2,h.cz,h.pay.pole.1,un,uv,high.eq,high.w2,high.w5,g0x0,wax1,ge8,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax1,ge8,d0x1,d0x3]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb3 g0x0 with d1x0|⟨d1x0,d1x1,d1x2⟩|d1x0
    ·linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,ie,la,high.eq,g0x0,g0x1,y,d1x0]
    ·linarith only[h.q.hi,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,lm,la,high.w2,g0x0,g0x1,y,d0x0,d1x0,d1x1,d1x2]
    ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,ut,lm,high.eq,g0x0,g0x1,y,d0x0,d1x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLedger65_s6_3_01

section UnitLedger65_s6_5_01
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem charge65_s6_5_01:MixRules62 .skip 16 ⟨100004,100004,-245270,52009,70635,22640,-47991,2584,16246,4,864,0,-25731,4,4,2826,1916⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.q.hr,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,yn,ezr,z0x0,z0x1,z0x2,z0x3]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,av,yn,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.limit,h.pay.pole.1,h.pay.floor,un,uv,ay,ezr,z0x0,z0x1,d0x1]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,ay,erz,z0x0,z0x1,d0x0,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,h.limit,ut,erz,z0x0,z0x1,d0x0,d0x3,d1x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ay,ezr,erz,z0x0,z0x1,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d0x3,d1x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.cz,ut,yn,erz,z0x0,z0x1,d0x0,d0x2,d0x3]
   ·rcases step53 w (0) with d1x0|d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.cz,h.limit,ut,yn,z0x0,z0x1,d0x0,d0x3,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,h.pay.pole.1,yn,z0x0,z0x1,d0x3,d1x0,d2x0,d2x1,d2x5,vr]
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.pole.1,un,ay,ezr,hz.hw,z0x0,z0x1,d0x2,d0x3,d1x0,d2x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,erz,z0x0,z0x1,d0x0,d1x0,d2x0]
   ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.q.hr,h.cz,h.pay.pole.1,un,ay,ezr,erz,z0x0,z0x1,d0x3,d1x0]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,un,ezr,erz,z0x0,z0x1,d1x0]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,h.pay.floor,un,av,yn,ezr,erz,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.cz,h.pay.floor,ut,yn,rb,ezr,erz,az,z0x0,z0x1]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,yn,kz,kwz,z0x0,z0x1]
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.q.hK,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,ie,z0x0,z0x1,d0x0]
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·linarith only[h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,her,z0x0,z0x1,d0x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,z0x0,z0x1,d0x0]
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·linarith only[z0x0,d0x0]
   ·rcases hf with d1x0|d1x0
    ·linarith only[h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,hg,ie,z0x0,z0x2,d0x1,d1x0]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hX,h.q.he.1,h.q.ha,h.b0,h.cz,h.pay.pos,ut,av,yn,cm,hg,ef,hw,z0x0,z0x2,d0x1,d1x0,d2x0]
     ·rcases step53 r (17) with d3x0|d3x0
      ·linarith only[hg,d0x0,d1x0,d2x1,d2x3,d3x0]
      ·linarith only[h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,cm,ie,z0x0,z0x2,d0x1,d1x0,d2x0,d2x1,d2x5,d3x0]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,cm,ie,gr,her,hw,z0x2,d0x0]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,z0x0,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.cz,h.pay.pole.1,h.pay.floor,uv,av,yn,cm,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,hL,hX,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,yn,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0]
   ·linarith only[h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,yn,ie,hs,rv,g0x0,wax0,wax1,wax2]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,ie,hs,hL,hX,xmu,g0x0,y,d0x0]
   ·linarith only[h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,ur,ay,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0]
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
   ·rcases step53 r (15) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,ie,hw,high.eq,g0x0,wax0,wax1,wax2,d0x0]
   ·rcases splitGap53 h.q.hp (by decide) (6) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (8) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,g0x0,wax0,wax1,d0x0,d2x0,d3x0]
       ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d2x0,d3x2]
      ·rcases step53 r (14) with d3x0|d3x0
       ·linarith only[h.q.ha,hg,high.eq,wax0,d2x0,d3x0]
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (7) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,d1x0,d4x0,d5x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,wax0,wax1,d1x0,d2x0,d4x1,d4x2]
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hi,ie,hw,high.eq,g0x0,d1x0,d1x1,d2x0]
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (12) with d2x0|d2x0
      ·linarith only[h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (6) with d4x0|d4x0
        ·rcases step53 w (19) with d5x0|d5x0
         ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d4x0,d5x0]
         ·rcases step53 i (0) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,wax0,d4x0,d5x0,d6x0]
          ·rcases step53 k (8) with d7x0|d7x0
           ·linarith only[h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d7x0]
           ·linarith only[h.q.hc,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,wax3,d1x0,d2x0,d3x0,d4x0,d6x0,d7x0]
        ·linarith only[h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,wax0,wax1,wax2,wax3,d1x0,d3x1,d3x2]
     ·rcases splitGap53 h.q.hp (by decide) (6) with d2x0|d2x0
      ·linarith only[h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,wax3,d1x0,d1x1,d1x5,d2x0]
   ·rcases step53 r (10) with d0x0|d0x0
    ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (21) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·linarith only[h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d2x0,d5x0]
         ·linarith only[h.q.hc,h.q.hL,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0]
        ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d2x0,d3x2]
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (10) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ie,high.eq,g0x0,wax0,wax1,wax2,d2x0,d3x0,d4x0]
        ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,ie,high.eq,wax0,wax1,wax2,d1x0,d2x0,d3x1,d3x2]
     ·rcases step53 r (12) with d2x0|d2x0
      ·linarith only[hg,high.eq,wax0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0]
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·rcases splitGap53 h.modT (by decide) (3) with d2x0|d2x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,yn,ie,lm,high.eq,high.w2,g0x0,wax0,y7,d0x0,d1x1,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d2x0,d3x0,d4x0]
        ·rcases step53 T (13) with d4x0|d4x0
         ·rcases step53 p (27) with d5x0|d5x0
          ·rcases step53 k (17) with d6x0|d6x0
           ·rcases step53 e (0) with d7x0|d7x0
            ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d6x0,d7x0]
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,um,ay,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d3x2,d7x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ay,high.eq,g0x0,eq7,y7,d0x0,d1x1,d4x0,d5x0,d6x0]
          ·rcases step53 k (17) with d6x0|d6x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.cz,um,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,d3x2,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,eq7,y7,d0x0,d1x1,d3x2,d4x0,d6x0]
         ·rcases step53 k (17) with d5x0|d5x0
          ·rcases step53 e (0) with d6x0|d6x0
           ·linarith only[h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0]
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,um,ay,lm,high.eq,g0x0,wax0,y7,d0x0,d3x2,d4x0,d6x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,um,ay,high.eq,g0x0,eq7,y7,d0x0,d1x1,d2x0,d3x2,d5x0]
       ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
        ·rcases step53 r (10) with d4x0|d4x0
         ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.cz,h.pay.pos,av,ay,lm,high.eq,g0x0,wax0,y7,d0x0,d2x0,d3x0,d4x0]
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d2x0,d3x0,d4x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,um,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d2x0,d4x2]
      ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
       ·rcases step53 r (10) with d3x0|d3x0
        ·linarith only[h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0]
        ·linarith only[h.q.hL,h.q.hX,h.cz,ut,yn,cm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x2,d1x3,d2x0,d3x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.cz,ut,ay,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3,d2x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.ha,h.cz,ut,yn,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3]
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·linarith only[d0x4,d1x0]
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,yn,ie,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x5,d1x3]
      ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
      ·linarith only[ie,high.w2,d0x0,d0x1,d1x1]
    ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.cz,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,d0x0]
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pole.1,h.pay.floor,yn,ie,high.eq,high.w2,g0x0,wax1,ge8,d0x0,d0x1,d0x5]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·linarith only[h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,ie,high.eq,g0x0,g0x1,y,d0x0]
   ·linarith only[h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,yn,ie,high.eq,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2]
   ·linarith only[h.q.hL,h.q.hX,h.q.hi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,ay,ie,high.eq,high.w2,high.w5,g0x0,g0x1,y,d0x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,ie,high.eq,high.w2,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLedger65_s6_5_01
