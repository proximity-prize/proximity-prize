import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalA64At2048x65
set_option linter.all false
set_option Elab.async false
section UnitLocalA64At1024x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At1024x65

section UnitLocalA64At128x65
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def price0fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1856333212 (.sub (.v 0) (.v 1))) (.mul 1750982119 (.v 1))) (.mul (-1644500558) (.v 2))) (.mul 507145820 (.v 3))) (.mul 851673963 (.sub (.v 4) (.v 5)))) (.mul (-1358812763) (.v 6))) (.mul 479419312 (.v 7))) (.mul 24721644 (.v 8))) (.mul 351891787 (.v 9))) (.mul 233610604 (.v 10))) (.mul 42686987 (.v 11))) (.mul 14497267 (.v 12))) (.mul 38933434 (.v 13))) (.k 0)
private noncomputable def price0fr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def price0fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def price0fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def price0fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def price0fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def price0fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def price0fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def price0fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def price0fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price0fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def price0fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def price0fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def price0fr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def price0fr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def price0fr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def price0fr16:FQ.R:=.le (.k 128) (.v 10)
private noncomputable def price0fr17:FQ.R:=.le (.mul (-6) (.k 128)) (.v 13)
private noncomputable def price0fr18:FQ.R:=.le (.neg (.k 128)) (.v 11)
private noncomputable def price0fr19:FQ.R:=.le (.mul (-2) (.k 128)) (.v 12)
private noncomputable def price0fr20:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def price0fr21:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def price0fr22:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def price0fr23:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def price0fr24:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def price0fr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 8)
private noncomputable def price0fr26:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def price0fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 128)
private noncomputable def price0fr28:FQ.R:=.le (.mul (-4) (.k 128)) (.v 13)
private noncomputable def price0fr29:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price0fr30:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def price0fr31:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def price0fr32:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def price0fr33:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def price0fr34:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def price0fr35:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def price0fr36:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def price0fr37:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def price0fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price0fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def price0fr40:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 14))
private noncomputable def price0fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price0fr42:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def price0fr43:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def price0fr44:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def price0fr45:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def price0fr46:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 128)
private noncomputable def price0fr47:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def price0fr48:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def price0fr49:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def price0fr50:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 15))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price0fr51:FQ.R:=.le (.v 3) (.k 35)
private noncomputable def price0fr52:FQ.R:=.le (.v 8) (.k 479)
private noncomputable def price0fr53:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def price0fr54:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price0fr55:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def price0fr56:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def price0fr57:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def price0fr58:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def price0fr59:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def price0fr60:FQ.R:=.eq (.v 0) (.k 1)
private noncomputable def price0fr61:FQ.R:=.le (.v 3) (.k 34)
private noncomputable def price0fr62:FQ.R:=.le (.add (.k 479) (.k 1)) (.v 8)
private noncomputable def price0fr63:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 3)
private noncomputable def price0fr64:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 128)
private noncomputable def price0fr65:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def price0fr66:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def price0fr67:FQ.R:=.le (.add (.k 35) (.k 1)) (.v 3)
private noncomputable def price0fr68:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 15))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def price0fr69:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def price0fr70:FQ.R:=.le (.mul 2 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def price0fr71:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def price0fr72:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def price0fr73:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 128))
private noncomputable def price0fr74:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 15))
private noncomputable def price0fr75:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 128))
private noncomputable def price0fr76:FQ.R:=.le (.neg (.k 128)) (.v 12)
private noncomputable def price0fr77:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr78:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def price0fr79:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def price0fr80:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def price0fr81:FQ.R:=.le (.v 14) (.k 0)
private noncomputable def price0fr82:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def price0fr83:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def price0fr84:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 14)))
private noncomputable def price0fr85:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def price0fr86:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 14)
private noncomputable def price0fr87:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def price0fr88:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 14))) (.k 1)) (.v 3)
private noncomputable def price0fr89:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 14))) (.mul 2 (.v 15))
private noncomputable def price0fr90:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 14))))) (.mul 2 (.v 8))
private noncomputable def price0fr91:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 14))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def price0fr92:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def price0fr93:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def price0fr94:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def price0fr95:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price0fr96:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def price0fr97:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def price0fr98:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def price0fr99:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def price0fr100:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def price0fr101:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 128))
private noncomputable def price0fr102:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def price0fr103:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1856333212 (.sub (.v 0) (.v 1))) (.mul 1750982119 (.v 1))) (.mul (-1644500558) (.v 2))) (.mul 507145820 (.v 3))) (.mul 851673963 (.sub (.v 4) (.v 5)))) (.mul (-1358812763) (.v 6))) (.mul 479419312 (.v 7))) (.mul 10 (.v 6))) (.mul 24721644 (.v 8))) (.mul 351891787 (.v 9))) (.mul (-798233262) (.v 10))) (.mul 233610604 (.v 11))) (.mul 42686987 (.v 12))) (.mul 14497267 (.v 13))) (.mul 38933434 (.v 14))) (.k 0)
private noncomputable def price0fr104:FQ.R:=.le (.mul (-2) (.k 128)) (.v 13)
private noncomputable def price0fr105:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def price0fr106:FQ.R:=.le (.sub (.v 10) (.k 128)) (.v 7)
private noncomputable def price0fr107:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def price0fr108:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def price0fr109:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def price0fr110:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def price0fr111:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def price0fr112:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def price0fr113:FQ.R:=.le (.add (.mul (-6) (.k 128)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def price0fr114:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def price0fr115:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def price0fr116:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr117:FQ.R:=.le (.mul (-6) (.k 128)) (.v 14)
private noncomputable def price0fr118:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 128)
private noncomputable def price0fr119:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def price0fr120:FQ.R:=.le (.add (.k 128) (.v 6)) (.v 4)
private noncomputable def price0fr121:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 128))
private noncomputable def price0fr122:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def price0fr123:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def price0fr124:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def price0fr125:FQ.R:=.le (.mul 3 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr126:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def price0fr127:FQ.R:=.le (.neg (.k 128)) (.v 13)
private noncomputable def price0fr128:FQ.R:=.le (.v 17) (.k 128)
private noncomputable def price0fr129:FQ.R:=.le (.mul (-2) (.k 128)) (.v 14)
private noncomputable def price0fr130:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def price0fr131:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def price0fr132:FQ.R:=.le (.v 16) (.k 128)
private noncomputable def price0fr133:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def price0fr134:FQ.R:=.le (.v 17) (.mul 2 (.k 128))
private noncomputable def price0fr135:FQ.R:=.le (.mul 2 (.k 128)) (.v 12)
private noncomputable def price0fr136:FQ.R:=.le (.mul 0 (.k 128)) (.v 14)
private noncomputable def price0fr137:FQ.R:=.le (.v 16) (.mul 2 (.k 128))
private noncomputable def price0fr138:FQ.R:=.le (.v 17) (.mul 3 (.k 128))
private noncomputable def price0fr139:FQ.R:=.le (.k 128) (.v 13)
private noncomputable def price0fr140:FQ.R:=.le (.mul 7 (.k 128)) (.v 14)
private noncomputable def price0fr141:FQ.R:=.le (.v 16) (.mul 3 (.k 128))
private noncomputable def price0fr142:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def price0fr143:FQ.R:=.eq (.v 10) (.k 128)
private noncomputable def price0fr144:FQ.R:=.le (.mul 4 (.k 128)) (.v 12)
private noncomputable def price0fr145:FQ.R:=.le (.mul 3 (.k 128)) (.v 13)
private noncomputable def price0fr146:FQ.R:=.le (.mul 15 (.k 128)) (.v 14)
private noncomputable def price0fr147:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def price0fr148:FQ.R:=.le (.mul 3 (.v 15)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price0fr149:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def price0fr150:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def price0fr151:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def price0fr152:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr153:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def price0fr154:FQ.R:=.le (.sub (.v 17) (.k 128)) (.v 12)
private noncomputable def price0fr155:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 128))) (.v 13)
private noncomputable def price0fr156:FQ.R:=.le (.mul 2 (.k 128)) (.v 10)
private noncomputable def price0fr157:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def price0fr158:FQ.R:=.le (.sub (.v 16) (.k 128)) (.v 12)
private noncomputable def price0fr159:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 128))) (.v 13)
private noncomputable def price0fr160:FQ.R:=.le (.add (.mul (-4) (.k 128)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def price0fr161:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 128))
private noncomputable def price0fr162:FQ.R:=.le (.mul 2 (.k 128)) (.v 0)
private noncomputable def price0fr163:FQ.R:=.eq (.v 0) (.k 128)
private noncomputable def price0fr164:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def price0fr165:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def price0fr166:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def price0fr167:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def price0fr168:FQ.R:=.eq (.v 10) (.mul 3 (.k 128))
private noncomputable def price0fr169:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def price0fr170:FQ.R:=.le (.mul 4 (.k 128)) (.v 7)
private noncomputable def price0fr171:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def price0fr172:FQ.R:=.le (.k 128) (.v 5)
private noncomputable def price0fr173:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def price0fr174:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def price0fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 128))
private noncomputable def price0fr176:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 128))
private noncomputable def price0fr177:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def price0fr178:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def price0fr179:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def price0fr180:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 128))
private noncomputable def price0fr181:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 128))
private noncomputable def price0fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 128))
private noncomputable def price0fr183:FQ.R:=.le (.mul 3 (.k 128)) (.v 14)
private noncomputable def price0fr184:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def price0fr185:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 128))
private noncomputable def price0fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 44))
private noncomputable def price0fr187:FQ.R:=.le (.mul 2 (.add (.k 44) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr188:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def price0fr189:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price0fr190:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 128))
private noncomputable def price0fr191:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def price0fr192:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def price0fr193:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def price0fr194:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def price0fr195:FQ.R:=.le (.v 8) (.k 373)
private noncomputable def price0fr196:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def price0fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 128))
private noncomputable def price0fr198:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def price0fr199:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def price0fr200:FQ.R:=.le (.add (.k 373) (.k 1)) (.v 8)
private noncomputable def price0fr201:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def price0fr202:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def price0fr203:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def price0fr204:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def price0fr205:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def price0fr206:FQ.R:=.le (.k 128) (.v 4)
private noncomputable def price0fr207:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def price0fr208:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price0fr209:FQ.R:=.le (.v 2) (.k 85)
private noncomputable def price0fr210:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 0)
private noncomputable def price0fr211:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 42))
private noncomputable def price0fr212:FQ.R:=.le (.mul 5 (.v 16)) (.add (.add (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def price0fr213:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def price0fr214:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def price0fr215:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def price0fr216:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def price0fr217:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def price0fr218:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def price0fr219:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def price0fr220:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def price0fr221:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def price0fr222:FQ.R:=.le (.mul 7 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr223:FQ.R:=.le (.mul 8 (.k 128)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def price0fr224:FQ.R:=.eq (.v 10) (.mul 2 (.k 128))
private noncomputable def price0fr225:FQ.R:=.le (.mul (-4) (.k 128)) (.v 14)
private noncomputable def price0fr226:FQ.R:=.le (.mul 4 (.k 128)) (.v 10)
private noncomputable def price0fr227:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1861387531 (.sub (.v 0) (.v 1))) (.mul 1714236277 (.v 1))) (.mul (-1642905854) (.v 2))) (.mul 498890462 (.v 3))) (.mul 858617053 (.sub (.v 4) (.v 5)))) (.mul (-1357500495) (.v 6))) (.mul 499773498 (.v 7))) (.mul 24697785 (.v 8))) (.mul 359825042 (.v 9))) (.mul 242416276 (.v 10))) (.mul 42570387 (.v 11))) (.mul 10479192 (.v 12))) (.mul 40401046 (.v 13))) (.k 0)
private noncomputable def price0fr228:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def price0fr229:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def price0fr230:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def price0fr231:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1861387531 (.sub (.v 0) (.v 1))) (.mul 1714236277 (.v 1))) (.mul (-1642905854) (.v 2))) (.mul 498890462 (.v 3))) (.mul 858617053 (.sub (.v 4) (.v 5)))) (.mul (-1357500495) (.v 6))) (.mul 499773498 (.v 7))) (.mul 1642935864 (.v 6))) (.mul 24697785 (.v 8))) (.mul 359825042 (.v 9))) (.mul (-807726815) (.v 10))) (.mul 242416276 (.v 11))) (.mul 42570387 (.v 12))) (.mul 10479192 (.v 13))) (.mul 40401046 (.v 14))) (.k 0)
private noncomputable def price0fr232:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 15)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 15))
private noncomputable def price0fr233:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 128))
private noncomputable def price0fr234:FQ.R:=.le (.v 4) (.k 89)
private noncomputable def price0fr235:FQ.R:=.le (.add (.k 89) (.k 1)) (.v 4)
private noncomputable def price0fr236:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def price0fr237:FQ.R:=.le (.v 3) (.k 83)
private noncomputable def price0fr238:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def price0fr239:FQ.R:=.le (.add (.k 83) (.k 1)) (.v 3)
private noncomputable def price0fr240:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def price0fr241:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def price0fr242:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def price0fr243:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 6)) (.v 8)) (.v 3))
private noncomputable def price0fr244:FQ.R:=.eq (.v 6) (.k 128)
private noncomputable def price0fr245:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 7))) (.mul 6 (.k 128))
private noncomputable def price0fr246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.v 4)) (.v 8))
private noncomputable def price0fr247:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 7))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 5))
private noncomputable def price0fr248:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 42))
private noncomputable def price0fr249:FQ.R:=.le (.v 5) (.k 373)
private noncomputable def price0fr250:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def price0fr251:FQ.R:=.le (.v 8) (.k 399)
private noncomputable def price0fr252:FQ.R:=.le (.add (.k 399) (.k 1)) (.v 8)
private noncomputable def price0fr253:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 42))
private noncomputable def price0fr254:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
@[reducible] private noncomputable def price0frc0:List FQ.C:=[⟨[price0fr48,price0fr49],[1,1]⟩,⟨[price0fr59,price0fr60],[1,1]⟩,⟨[price0fr49,price0fr48],[1,1]⟩,⟨[price0fr162,price0fr163],[1,1]⟩]
private theorem price0frk0:FQ.allOk 1 price0frc0=true:=by decide +kernel
@[reducible] private noncomputable def price0frc1:List FQ.C:=[⟨[price0fr150,price0fr49,price0fr151],[1,1,1]⟩,⟨[price0fr150,price0fr210,price0fr211],[1,1,1]⟩]
private theorem price0frk1:FQ.allOk 2 price0frc1=true:=by decide +kernel
@[reducible] private noncomputable def price0frc2:List FQ.C:=[⟨[price0fr42,price0fr71,price0fr72,price0fr73,price0fr74],[4,4,4,1,4]⟩,⟨[price0fr205,price0fr8,price0fr206,price0fr207,price0fr208,price0fr201,price0fr209],[7,6,8,2,3,3,12]⟩,⟨[price0fr205,price0fr2,price0fr215,price0fr216,price0fr217,price0fr218],[2,1,1,1,(-3),1]⟩,⟨[price0fr205,price0fr8,price0fr206,price0fr207,price0fr208,price0fr201,price0fr253],[19,6,8,2,3,3,12]⟩]
private theorem price0frk2:FQ.allOk 6 price0frc2=true:=by decide +kernel
@[reducible] private noncomputable def price0frc3:List FQ.C:=[⟨[price0fr8,price0fr21,price0fr22,price0fr42,price0fr43,price0fr44,price0fr45,price0fr46,price0fr47],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[price0fr21,price0fr22,price0fr20,price0fr42,price0fr171,price0fr172,price0fr173,price0fr174,price0fr175],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[price0fr21,price0fr22,price0fr20,price0fr42,price0fr171,price0fr172,price0fr173,price0fr174,price0fr176],[14,6,1,2,2,2,5,(-1),1]⟩]
private theorem price0frk3:FQ.allOk 8 price0frc3=true:=by decide +kernel
@[reducible] private noncomputable def price0frc4:List FQ.C:=[⟨[price0fr241,price0fr42,price0fr242,price0fr243,price0fr244,price0fr245,price0fr246,price0fr247,price0fr248,price0fr249],[20,42,42,25,50,(-10),15,1,5,2]⟩]
private theorem price0frk4:FQ.allOk 9 price0frc4=true:=by decide +kernel
@[reducible] private noncomputable def price0frc5:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr7,price0fr8,price0fr10,price0fr28,price0fr62,price0fr63],[1,479419312,42686987,14497267,507138800,1750982119,58847368,105351093,233610604,351891787,851673963,851673963,38933434,24721644,507145820]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr7,price0fr8,price0fr10,price0fr28,price0fr62,price0fr63],[1,499773498,42570387,10479192,498883442,1714236277,74328252,147151254,242416276,359825042,858617053,858617053,40401046,24697785,498890462]⟩]
private theorem price0frk5:FQ.allOk 14 price0frc5=true:=by decide +kernel
@[reducible] private noncomputable def price0frc6:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr2,price0fr3,price0fr4,price0fr5,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr15],[1,479419312,707270305,105347583,3510,233610604,24721644,351891787,315111479,536569504,315107969,507135290,(-507138800),42686987,14497267,38933434]⟩,⟨[price0fr0,price0fr1,price0fr2,price0fr3,price0fr4,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr16,price0fr17],[1,479419312,707270305,105347583,3510,24721644,351891787,315111479,536569504,315107969,507135290,(-507138800),42686987,14497267,233610604,38933434]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr64,price0fr16,price0fr17],[2,958838624,85373974,28994534,983618185,3057723264,72158897,210702186,308237270,16481096,1055763042,642323269,2003157400,(-418383870),467221208,77866868]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr5,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr70,price0fr17],[2,958838624,85373974,28994534,983618185,3057723264,72158897,210702186,467221208,308237270,16481096,1055763042,642323269,2003157400,418383870,77866868]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr6,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr79],[3,1438257936,128060961,1014270580,4047562176,191092541,507145820,700831812,74164932,(-126786455),43491801,116800302,3062167709,2904918394,2555021889,1055675361]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr80,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr81],[1,479419312,42686987,1750975099,105351093,233610604,24721644,351891787,7020,(-126784700),14497267,38933434,1358812763,1644500558,851673963,507145820]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr21,price0fr42,price0fr4,price0fr5,price0fr6,price0fr7,price0fr34,price0fr75,price0fr76,price0fr28,price0fr78,price0fr86],[4,1917677248,170747948,4707665202,5020141882,2296235194,2717639566,934442416,98886576,1407567148,727585850,851673963,57989068,155733736,3406695852,6124335418]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr75,price0fr76,price0fr28,price0fr96,price0fr97,price0fr78,price0fr98,price0fr24],[4,1917677248,170747948,7003928476,421404372,934442416,98886576,1407567148,851673963,57989068,155733736,6578002232,2717639566,3406695852,5435251052,6124335418]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr99,price0fr75,price0fr76,price0fr28,price0fr96,price0fr78,price0fr98,price0fr100],[4,1917677248,170747948,4975345196,421404372,934442416,98886576,1407567148,2028583280,851673963,57989068,155733736,(-885860180),3406695852,5435251052,3406695852]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr42,price0fr4,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr75,price0fr16,price0fr17],[12,5753031744,512243844,173967204,2319833356,18519059224,172808608,1437021724,296659728,4222701444,1774684668,13985919800,11657109280,2555021889,2803327248,467201208]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr101,price0fr102],[12,5753031744,512243844,173967204,2319833356,18519059224,172808608,1437021724,2803327248,296659728,4222701444,1774684668,13985919800,11657109280,2555021889,467201208]⟩,⟨[price0fr227,price0fr1,price0fr2,price0fr3,price0fr4,price0fr5,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr15],[1,499773498,679294737,147147744,3510,242416276,24697785,359825042,322569485,536054588,322565975,498879932,(-498883442),42570387,10479192,40401046]⟩,⟨[price0fr227,price0fr1,price0fr2,price0fr3,price0fr4,price0fr6,price0fr7,price0fr8,price0fr9,price0fr10,price0fr11,price0fr12,price0fr13,price0fr14,price0fr16,price0fr17],[1,499773498,679294737,147147744,3510,24697785,359825042,322569485,536054588,322565975,498879932,(-498883442),42570387,10479192,242416276,40401046]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr64,price0fr16,price0fr17],[2,999546996,85140774,20958384,1012938223,3060742498,96400037,294302508,324485524,16465190,1109324220,632922669,1985692324,(-414097131),484832552,80802092]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr23,price0fr3,price0fr5,price0fr32,price0fr69,price0fr34,price0fr10,price0fr11,price0fr70,price0fr17],[2,999546996,85140774,20958384,1012938223,3060742498,96400037,294302508,484832552,324485524,16465190,1109324220,632922669,1985692324,414097131,80802092]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr6,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr79],[6,2998640988,255422322,1995519728,8174982414,114873400,997780924,1454497656,148186710,(-249445231),62875152,242406276,6149483242,5866311428,5151702318,2158950252]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr20,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr81],[2,999546996,85140774,14040,3428472554,294302508,484832552,49395570,719650084,(-249445231),20958384,80802092,2715015030,3285811708,1717234106,997780924]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr21,price0fr42,price0fr4,price0fr5,price0fr6,price0fr7,price0fr34,price0fr75,price0fr76,price0fr28,price0fr78,price0fr86],[4,1999093992,170281548,4730507014,4987931670,2126410014,2715015030,969665104,98791140,1439300168,699494966,858617053,41916768,161604184,3434468212,6149483242]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr75,price0fr76,price0fr28,price0fr24,price0fr96,price0fr97,price0fr78,price0fr98],[4,1999093992,170281548,6856945108,588605016,969665104,98791140,1439300168,858617053,41916768,161604184,6149483242,6571623416,2715015030,3434468212,5430001980]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr229,price0fr32,price0fr80,price0fr75,price0fr76,price0fr28,price0fr77,price0fr230,price0fr56],[2,999546996,85140774,3428458514,294302508,484832552,49395570,277933938,719650084,14040,(-249441721),20958384,80802092,2715000990,997780924,3285811708]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr2,price0fr3,price0fr5,price0fr6,price0fr7,price0fr99,price0fr75,price0fr76,price0fr28,price0fr100,price0fr96,price0fr78,price0fr98],[4,1999093992,170281548,4861383260,588605016,969665104,98791140,1439300168,1995561848,858617053,41916768,161604184,3434468212,(-853968492),3434468212,5430001980]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr4,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr75,price0fr16,price0fr17],[12,5997281976,510844644,125750304,2333911580,18236839504,326121076,1439693972,296373420,4317900504,1667603628,13956094360,11743098608,2575851159,2908995312,484812552]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr4,price0fr5,price0fr6,price0fr32,price0fr92,price0fr34,price0fr80,price0fr101,price0fr102],[12,5997281976,510844644,125750304,2333911580,18236839504,326121076,1439693972,2908995312,296373420,4317900504,1667603628,13956094360,11743098608,2575851159,484812552]⟩]
private theorem price0frk6:FQ.allOk 15 price0frc6=true:=by decide +kernel
@[reducible] private noncomputable def price0frc7:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr20,price0fr21,price0fr22,price0fr23,price0fr24,price0fr3,price0fr5,price0fr25,price0fr10,price0fr26,price0fr27,price0fr28,price0fr29],[18,8629547616,768365766,260950806,14658839378,47656474153,2727659453,2014297642,1852556740,1896319674,4204990872,93097805,5905606732,31359305640,(-5987269670),700801812,351891787]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr32,price0fr33,price0fr34,price0fr10,price0fr27,price0fr28,price0fr35],[2,958838624,85373974,28994534,143106576,804273742,210702186,467221208,2003157400,72158897,236078373,16481096,1860036784,714482166,(-919173220),77866868,2003157400]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr23,price0fr3,price0fr5,price0fr31,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr38],[2,958838624,85373974,28994534,707714230,1211746564,618055140,210702186,467221208,247216440,96427026,851673963,2497590280,(-500789350),77866868,147890389,24721644]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr26,price0fr27,price0fr28,price0fr39],[1,479419312,42686987,14497267,185405310,601073555,578706128,105351093,233610604,370824660,351891787,851673963,851673963,259929380,(-250394675),38933434,12360822]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr24,price0fr3,price0fr5,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr40,price0fr41],[2,958838624,85373974,28994534,707686150,222936964,28080,210702186,467221208,838048266,851673963,1755969040,(-500789350),77866868,147890389,370810620,24721644]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr27,price0fr28,price0fr50,price0fr51,price0fr52,price0fr53],[229,109787022448,9775320023,3319874143,205654587292,24125400297,53496828316,232592577655,80583219223,387211877547,291122607537,(-100227575950),8915756386,4009103038,124409789500,2356949600,88135665385]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr3,price0fr5,price0fr31,price0fr32,price0fr27,price0fr28,price0fr37,price0fr50,price0fr54,price0fr51,price0fr55,price0fr56,price0fr57],[420,201356111040,17928534540,6088852140,44247459060,98116453680,510255558720,178851532230,(-119713253495),16352042280,31056981690,4835943681,237067706,62931314100,126936079830,690690234360,545336303525]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr32,price0fr34,price0fr27,price0fr28,price0fr37,price0fr50,price0fr51,price0fr52,price0fr58],[20,9588386240,853739740,289945340,35994569946,2107021860,4672212080,68133917040,8516739630,68884581106,(-21291849075),778668680,1478903890,851673963,40957521380,1208915046,45966695661]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr27,price0fr28,price0fr50,price0fr61],[1,479419312,42686987,14497267,256965618,678547347,105351093,233610604,988865760,351891787,357241083,435585512,604457523,(-309020550),38933434,12360822,234503500]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr7,price0fr8,price0fr34,price0fr10,price0fr64,price0fr28,price0fr65,price0fr66,price0fr67],[9,4314773808,384182883,130475403,2477501522,13028986443,948159837,2102495436,3167026083,3215169747,3920269608,5440117707,20601370,350400906,12360822,65924384,7778126100]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr26,price0fr27,price0fr28,price0fr68],[1,479419312,42686987,14497267,269678558,764016747,105351093,233610604,865257540,351891787,357241083,410159632,604457523,12712940,(-250394675),38933434,12360822]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr87,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89],[6,2876515872,256121922,8004546714,1865270064,926061250,1558167808,1401663624,2111350722,148329864,2870398909,86983602,233600604,3634332116,5110043778,12594773852,6371551858]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr90],[6,2876515872,256121922,7782051918,4238547888,629401522,1261508080,1401663624,2111350722,2870398909,86983602,233600604,4820971028,5110043778,14968051676,6371551858,74164932]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr65],[6,2876515872,256121922,7782051918,3496898568,876617962,1508724520,1401663624,2111350722,3303027679,86983602,233600604,3832105268,5110043778,16204133876,5135469658,74164932]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr91],[6,2876515872,256121922,7782051918,2755249248,1123834402,1755940960,1401663624,2111350722,3364831789,86983602,233600604,2843239508,5110043778,15956917436,5382686098,74164932]⟩,⟨[price0fr0,price0fr1,price0fr18,price0fr30,price0fr2,price0fr3,price0fr5,price0fr6,price0fr92,price0fr75,price0fr76,price0fr28,price0fr77,price0fr56,price0fr93,price0fr94,price0fr95],[18,8629547616,768365766,14406875205,1275546162,1896319674,4204990872,93097805,30242131980,1759458935,260950806,700801812,8292295594,29601010044,18430918516,1759458935,351891787]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr82,price0fr3,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr106,price0fr16,price0fr107,price0fr108],[1,42686987,14497267,1358812753,392162336,507145820,105351093,233610604,24721644,351891787,792826595,1644500558,479419312,1384533976,38933434,851673963]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr106,price0fr16,price0fr116,price0fr117,price0fr108],[3,128060961,43491801,4076438259,985394467,191092541,507145820,700831812,74164932,1055675361,349896505,2904918394,1438257936,5167893568,126786455,116800302,3062167709]⟩,⟨[price0fr103,price0fr104,price0fr30,price0fr2,price0fr22,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr119,price0fr120,price0fr121,price0fr14,price0fr117],[3,43491801,1970712400,6508809403,2461247227,191092541,507145820,700831812,74164932,1055675361,443671167,1438257936,956441850,2105725859,(-126786455),128060961,116800302]⟩,⟨[price0fr103,price0fr1,price0fr2,price0fr3,price0fr13,price0fr6,price0fr36,price0fr32,price0fr142,price0fr9,price0fr131,price0fr143,price0fr144,price0fr145,price0fr146,price0fr56,price0fr147],[1,479419312,1603098760,105351093,233610604,24721644,1210936424,351891787,7030,147876329,(-507145820),798233262,42686987,14497267,38933434,1644500558,507145820]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr36,price0fr32,price0fr92,price0fr148,price0fr143,price0fr144,price0fr145,price0fr146,price0fr149],[2,958838624,2573690482,1266846412,148553245,359255431,467221208,49443288,143935024,703783574,295780778,779706451,1596466524,85373974,28994534,77866868,2698374784]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr131,price0fr143,price0fr144,price0fr145,price0fr146,price0fr96,price0fr78,price0fr152],[3,1438257936,1014270550,4047562176,191092541,507145820,700831812,74164932,1055675361,(-507145820),2394699786,128060961,43491801,116800302,2904918394,2555021889,3062167709]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr21,price0fr23,price0fr3,price0fr5,price0fr87,price0fr111,price0fr34,price0fr10,price0fr11,price0fr228,price0fr64,price0fr28,price0fr95],[18,8995922964,766266966,188625456,14056965516,4817027942,2648722572,4363492968,84735088,1883860298,3356886634,3102637820,16091624158,15494727734,(-6012727675),727218828,359825042]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr32,price0fr33,price0fr34,price0fr10,price0fr27,price0fr28,price0fr35],[2,999546996,85140774,20958384,158511988,717842076,294302508,484832552,1985692324,96400037,228085487,16465190,1827166296,729322706,(-910520212),80802092,1985692324]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr23,price0fr3,price0fr5,price0fr31,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr38],[2,999546996,85140774,20958384,652451110,1179528640,617458665,294302508,484832552,246977850,111864041,858617053,2479648024,(-496423081),80802092,138966969,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr26,price0fr27,price0fr28,price0fr39],[2,999546996,85140774,20958384,370452735,1146406810,1156306952,294302508,484832552,740933550,719650084,1717234106,1717234106,503825224,(-496423081),80802092,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr2,price0fr21,price0fr24,price0fr3,price0fr5,price0fr36,price0fr32,price0fr26,price0fr27,price0fr28,price0fr37,price0fr40,price0fr41],[2,999546996,85140774,20958384,652423030,191673400,28080,294302508,484832552,852769511,858617053,1738742554,(-496423081),80802092,138966969,370452735,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr10,price0fr27,price0fr28,price0fr50,price0fr51,price0fr52,price0fr53],[229,114448131042,9748618623,2399734968,206236226184,33697637166,55513327204,227611155601,82399934618,385838361613,291230833375,(-98183899900),9251839534,3927355996,121395443962,2198919227,86577324079]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr3,price0fr5,price0fr31,price0fr32,price0fr27,price0fr28,price0fr37,price0fr50,price0fr54,price0fr51,price0fr55,price0fr56,price0fr57],[420,209904869160,17879562540,4401260640,61803526680,101814835920,490366987500,180309581130,(-112978175635),16968439320,29183063490,4597645593,392592838,42769171260,128444232630,690020458680,545199015745]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr21,price0fr3,price0fr5,price0fr31,price0fr32,price0fr34,price0fr27,price0fr28,price0fr37,price0fr50,price0fr51,price0fr52,price0fr58],[20,9995469960,851407740,209583840,37608437846,2943025080,4848325520,68689364240,8586170530,70466554926,(-21465426325),808020920,1389669690,858617053,41539213940,1223278406,47609630291]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr27,price0fr28,price0fr50,price0fr61],[2,999546996,85140774,20958384,528978763,1254597680,294302508,484832552,1975822800,719650084,729322706,839254896,1223278406,(-617444625),80802092,24697785,484086176]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr7,price0fr8,price0fr34,price0fr10,price0fr64,price0fr28,price0fr65,price0fr66,price0fr67],[18,8995922964,766266966,188625456,5090112667,25122138720,2648722572,4363492968,6476850756,6563904354,7553294064,11009505654,41162975,727218828,24697785,131721520,15401452416]⟩]
private theorem price0frk7:FQ.allOk 16 price0frc7=true:=by decide +kernel
@[reducible] private noncomputable def price0frc8:List FQ.C:=[⟨[price0fr227,price0fr1,price0fr18,price0fr19,price0fr30,price0fr2,price0fr3,price0fr5,price0fr31,price0fr7,price0fr8,price0fr34,price0fr10,price0fr26,price0fr27,price0fr28,price0fr68],[2,999546996,85140774,20958384,538848287,1471966958,294302508,484832552,1728844950,719650084,729322706,819515848,1223278406,9869524,(-496423081),80802092,24697785]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr87,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89],[12,5997281976,510844644,15993632520,3902281188,1316449340,3082264388,2908995312,4317900504,296373420,5774081705,125750304,484812552,7385812696,10303404636,25289470948,12792922184]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr90],[12,5997281976,510844644,15549072390,8644255908,723702500,2489517548,2908995312,4317900504,5774081705,125750304,484812552,9756800056,10303404636,30031445668,12792922184,148186710]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr65],[6,2998640988,255422322,7774536195,3581194404,608829100,1491736624,1454497656,2158950252,3319252090,62875152,242406276,3890488628,5151702318,16250612084,5161571842,74093355]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr2,price0fr42,price0fr4,price0fr5,price0fr7,price0fr75,price0fr76,price0fr28,price0fr56,price0fr78,price0fr88,price0fr89,price0fr91],[12,5997281976,510844644,15549072390,5680521708,1711613900,3477428948,2908995312,4317900504,6761993105,125750304,484812552,5805154456,10303404636,32007268468,10817099384,148186710]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr30,price0fr3,price0fr5,price0fr6,price0fr92,price0fr34,price0fr75,price0fr76,price0fr28,price0fr24,price0fr56,price0fr93,price0fr94,price0fr95],[36,17991845928,1532533932,29327999472,5297445144,8726985936,169470176,77656273900,15943767928,7727553477,377250912,1454437656,16517212228,43200842816,53942560832,3598250420,719650084]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr2,price0fr22,price0fr3,price0fr13,price0fr6,price0fr7,price0fr32,price0fr92,price0fr106,price0fr16,price0fr219,price0fr107,price0fr108],[2,85140774,20958384,3999269232,2714940970,294302508,484832552,49395570,359923493,359726591,997780924,999546996,2818561578,570870738,80802092,1717234106]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr2,price0fr22,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr16,price0fr219,price0fr116,price0fr117,price0fr108],[6,255422322,62875152,7058008786,3319897400,114873400,997780924,1454497656,148186710,2158950252,833801814,2998640988,10451246582,1712612214,249445231,242406276,6149483242]⟩,⟨[price0fr231,price0fr104,price0fr2,price0fr3,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr16,price0fr219,price0fr232,price0fr119,price0fr120,price0fr121,price0fr14,price0fr117],[4,41916768,9380467414,89714554,969665104,98791140,1439300168,555867876,1999093992,321983652,4020193692,498890462,1553796920,2379561754,(-249445231),170281548,161604184]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr131,price0fr164,price0fr143,price0fr144,price0fr145,price0fr146],[6,2998640988,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,(-997780924),2933155714,4846360890,255422322,62875152,242406276]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr219,price0fr143,price0fr185,price0fr15,price0fr129,price0fr235,price0fr78,price0fr237],[3,1499320494,127711161,4514880145,1705369138,2146822900,727248828,74093355,1079475126,856306107,2423180445,(-536705725),31437576,121203138,4722674059,2575851159,4943797314]⟩]
private theorem price0frk8:FQ.allOk 16 price0frc8=true:=by decide +kernel
@[reducible] private noncomputable def price0frc9:List FQ.C:=[⟨[price0fr0,price0fr1,price0fr18,price0fr82,price0fr4,price0fr5,price0fr6,price0fr7,price0fr83,price0fr34,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr84,price0fr85,price0fr86],[1,479419312,42686987,2047418733,105351093,233610604,24721644,351891787,1750975099,507138800,14497267,38933434,851673963,715957386,851673963,1750975099,1750975099,3607301291]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr112,price0fr113,price0fr114],[10,426869870,144972670,13588127530,7367538502,4607054662,2678420276,3731931206,2336106040,247216440,1536469189,1982448681,1517280756,4794193120,9060531336,598101053,389334340,6124335418]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr118,price0fr117,price0fr114],[10,426869870,144972670,13588127530,7367538502,4607054662,2678420276,3731931206,2336106040,247216440,1536469189,1982448681,1517280756,4794193120,9060531336,598101053,389334340,6124335418]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr22,price0fr3,price0fr13,price0fr122,price0fr32,price0fr105,price0fr123,price0fr106,price0fr119,price0fr120,price0fr124,price0fr125,price0fr117],[1,42686987,14497267,900117672,2530664612,1546053457,105351093,233610604,24721644,351891787,73725457,24721644,479419312,318813950,433973437,803805548,176229743,38933434]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr16,price0fr131,price0fr14,price0fr127,price0fr132,price0fr129,price0fr133],[6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,(-1014291640),256121922,86983602,3062167709,233600604,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr16,price0fr131,price0fr137,price0fr135,price0fr15,price0fr136,price0fr133],[6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,(-1014291640),3062167709,256121922,86983602,233600604,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr16,price0fr131,price0fr141,price0fr135,price0fr139,price0fr140,price0fr133],[6,2876515872,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,7459271264,(-1014291640),3062167709,256121922,86983602,233600604,3062167709]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr105,price0fr106,price0fr131,price0fr158,price0fr159,price0fr156,price0fr160,price0fr133,price0fr161],[6,8152876518,1970788934,382185082,1014291640,1401663624,148329864,2111350722,699793010,5809836788,2876515872,(-1014291640),256121922,86983602,1328343228,233600604,3062167709,2251860977]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr9,price0fr131,price0fr164,price0fr159,price0fr156,price0fr160,price0fr165,price0fr166,price0fr167],[6,4933459494,4875707328,382185082,1014291640,1401663624,148329864,1166037345,945313377,3219417024,(-1014291640),2904918394,86983602,1328343228,233600604,256121922,554184810,(-2876515872)]⟩,⟨[price0fr103,price0fr2,price0fr3,price0fr13,price0fr6,price0fr36,price0fr32,price0fr142,price0fr9,price0fr131,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169,price0fr56,price0fr147],[3,4809296280,316053279,700831812,74164932,3632809272,1055675361,21090,443628987,(-1521437460),43491801,116800302,128060961,277092405,(-184752302),479419312,4933501674,1521437460]⟩,⟨[price0fr103,price0fr30,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr36,price0fr32,price0fr92,price0fr148,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169,price0fr149],[6,7721071446,3800539236,445659735,1077766293,1401663624,148329864,431805072,2111350722,887342334,2339119353,86983602,233600604,256121922,554184810,(-369504604),958838624,8095124352]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr131,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169,price0fr96,price0fr78,price0fr152],[3,1014270550,4047562176,191092541,507145820,700831812,74164932,1055675361,(-507145820),43491801,116800302,128060961,277092405,(-184752302),479419312,2904918394,2555021889,3062167709]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr9,price0fr106,price0fr131,price0fr164,price0fr159,price0fr160,price0fr165,price0fr166,price0fr170],[6,4933459494,4875707328,382185082,1014291640,1401663624,148329864,1166037345,945313377,3219417024,1548172644,(-1014291640),2904918394,86983602,233600604,256121922,554184810,1328343228]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr178,price0fr179,price0fr180,price0fr14,price0fr117],[2,958838624,28994534,1789458900,811255968,1645631026,467221208,49443288,433495601,270287973,387590660,1035048008,928166606,454450912,(-1315757266),210510393,85373974,77866868]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr104,price0fr30,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr181,price0fr136],[10,4794193120,426869870,144972670,9856196324,3635607296,875123456,6410351482,2336106040,247216440,2849154373,669763497,2392404212,4266338216,3731931206,(-6124335418),598101053,389334340]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr182,price0fr14,price0fr127,price0fr183],[10,4794193120,9856196324,3635607296,875123456,6410351482,2336106040,247216440,2849154373,669763497,2392404212,4266338216,3731931206,(-6124335418),598101053,426869870,144972670,389334340]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr30,price0fr21,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr123,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr186],[3,1438257936,128060961,7760207510,6539393350,1540279933,1856333212,700831812,74164932,1055675361,9587664639,4047562176,5700424566,(-4047562176),547807241,43491801,116800302,3683769251]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr30,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr8,price0fr123,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr187],[1,479419312,42686987,1029737420,934199050,202026961,307378054,233610604,24721644,351891787,393291063,414988342,31743422,(-414988342),26902572,14497267,38933434,329075333]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr22,price0fr3,price0fr13,price0fr122,price0fr105,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr190,price0fr14,price0fr117,price0fr191],[162,77665928544,2348557254,120224084639,37461301966,17066877066,37844917848,837880245,17544788529,29585377549,83230570687,236779345172,45454405588,269950196040,(-53885427030),6915291894,6307216308,3167026083]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr21,price0fr22,price0fr3,price0fr13,price0fr32,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr37,price0fr192,price0fr193,price0fr194,price0fr195],[30,14382579360,434918010,324501520146,324555274066,3160532790,7008318120,12775109445,173394218250,370735434360,(-70118406030),1280609610,1168003020,2218355835,57798143050,49281262820,6631481238,12521313156]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr109,price0fr13,price0fr32,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr198,price0fr199,price0fr200,price0fr56,price0fr201],[538,257927589856,7799529646,353860543832,125682504952,229100296047,25332340494,126657920330,581435973640,(-119878095160),22965599006,20946187492,39782514641,352854460310,5166698237,2966847998,531886839894,56678888034]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr21,price0fr109,price0fr3,price0fr13,price0fr32,price0fr179,price0fr202,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr200,price0fr203],[6,2876515872,86983602,8152876518,5060721476,689056286,7406068066,1401663624,2555021889,(-689056286),3731931206,3411287000,(-760718730),256121922,233600604,443671167,148329864,6773961508]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr2,price0fr3,price0fr13,price0fr7,price0fr184,price0fr189,price0fr143,price0fr190,price0fr14,price0fr117,price0fr194,price0fr96,price0fr204,price0fr78],[3,1438257936,43491801,4076438259,1335084302,316053279,700831812,1055675361,644337617,2360398483,3683375020,(-751184025),128060961,116800302,37082466,(-4508092258),273512957,2555021889]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr2,price0fr3,price0fr13,price0fr32,price0fr196,price0fr212,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr213,price0fr56,price0fr214],[2,958838624,28994534,1411049452,707714230,210702186,467221208,851673963,82405480,499518056,3264916828,(-500789350),85373974,77866868,147890389,24721644,3783433996,1214000222]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr21,price0fr22,price0fr3,price0fr13,price0fr32,price0fr219,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr220,price0fr221],[6,2876515872,86983602,1196538798,3504976394,632106558,1401663624,2555021889,7558565752,6151502572,15569411898,11322213080,(-2244017370),256121922,233600604,443671167,3626745138,148329864]⟩,⟨[price0fr103,price0fr1,price0fr104,price0fr30,price0fr21,price0fr3,price0fr13,price0fr32,price0fr219,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr220,price0fr221],[6,2876515872,86983602,3504976394,1196538798,632106558,1401663624,2555021889,11063542146,6151502572,15569411898,11322213080,(-2244017370),256121922,233600604,443671167,3626745138,148329864]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr104,price0fr30,price0fr21,price0fr3,price0fr13,price0fr7,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr222,price0fr117],[3,1438257936,128060961,43491801,3408838345,377194155,316053279,700831812,703037046,74164932,352638315,616581753,593434982,1237888125,1173528519,2496736108,528689229,116800302]⟩,⟨[price0fr103,price0fr1,price0fr76,price0fr104,price0fr30,price0fr21,price0fr3,price0fr13,price0fr7,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr117,price0fr223],[3,1438257936,128060961,43491801,3408838345,377194155,316053279,700831812,703037046,74164932,352638315,616581753,593434982,1237888125,1173528519,2496736108,116800302,528689229]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr196,price0fr177,price0fr179,price0fr202,price0fr224,price0fr167,price0fr225],[42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,(-14623962918),3973900698,(-24656768024),(-20135611104),1635204228]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr196,price0fr177,price0fr179,price0fr202,price0fr168,price0fr169,price0fr225],[42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,(-14623962918),3973900698,(-17944897656),6711870368,1635204228]⟩,⟨[price0fr103,price0fr76,price0fr104,price0fr30,price0fr2,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr196,price0fr177,price0fr179,price0fr202,price0fr226,price0fr170,price0fr225],[42,1792853454,608885214,44220316384,24792574260,16875378534,9811645368,1038309048,12754059477,2025395577,10573171764,2199757022,10650062220,(-14623962918),3973900698,4521156920,20135611104,1635204228]⟩,⟨[price0fr227,price0fr1,price0fr18,price0fr82,price0fr4,price0fr5,price0fr6,price0fr7,price0fr83,price0fr34,price0fr76,price0fr28,price0fr77,price0fr56,price0fr78,price0fr84,price0fr85,price0fr86],[1,499773498,42570387,1918817211,147151254,242416276,24697785,359825042,1714229257,498883442,10479192,40401046,858617053,555417396,858617053,1714229257,1714229257,3575609768]⟩]
private theorem price0frk9:FQ.allOk 17 price0frc9=true:=by decide +kernel
@[reducible] private noncomputable def price0frc10:List FQ.C:=[⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr112,price0fr113,price0fr114],[10,425703870,104791920,2854353690,7475487448,4571608518,2241283414,3712795954,2424162760,246977850,1671977241,1926273179,1577874724,4997734980,9219433314,609171822,404010460,6149483242]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr106,price0fr16,price0fr118,price0fr117,price0fr114],[10,425703870,104791920,2854353690,7475487448,4571608518,2241283414,3712795954,2424162760,246977850,1671977241,1926273179,1577874724,4997734980,9219433314,609171822,404010460,6149483242]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr2,price0fr22,price0fr3,price0fr13,price0fr122,price0fr32,price0fr105,price0fr123,price0fr106,price0fr219,price0fr119,price0fr120,price0fr124,price0fr125,price0fr117],[2,85140774,20958384,5003878794,1582657410,294302508,484832552,49395570,719650084,129747228,49395570,999546996,1524011500,615906634,903745192,1590527764,348236371,80802092]⟩,⟨[price0fr231,price0fr1,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr105,price0fr16,price0fr219,price0fr131,price0fr14,price0fr127,price0fr132,price0fr129,price0fr133],[6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,(-997780924),255422322,62875152,3074741621,242406276,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr105,price0fr16,price0fr219,price0fr131,price0fr137,price0fr135,price0fr15,price0fr136,price0fr133],[6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,(-997780924),3074741621,255422322,62875152,242406276,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr32,price0fr105,price0fr16,price0fr219,price0fr131,price0fr141,price0fr135,price0fr139,price0fr140,price0fr133],[6,2998640988,3738111386,114873400,997780924,1454497656,148186710,1659948700,499001552,4153699214,7452605594,1712612214,(-997780924),3074741621,255422322,62875152,242406276,3074741621]⟩,⟨[price0fr231,price0fr2,price0fr22,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr105,price0fr106,price0fr219,price0fr131,price0fr158,price0fr159,price0fr156,price0fr160,price0fr133,price0fr161],[6,7058008786,3319897400,114873400,997780924,1454497656,148186710,2158950252,833801814,2998640988,1712612214,(-997780924),255422322,62875152,1364720202,242406276,3074741621,2271631595]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr131,price0fr164,price0fr159,price0fr156,price0fr160,price0fr165,price0fr166,price0fr167],[6,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,(-997780924),2933155714,62875152,1364720202,242406276,255422322,547687704,(-2998640988)]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr131,price0fr164,price0fr159,price0fr160,price0fr165,price0fr166,price0fr168,price0fr169],[6,1712612214,7758081507,2799426621,114873400,997780924,1454497656,148186710,2158950252,416900907,(-997780924),2933155714,62875152,242406276,255422322,547687704,(-365173206),999546996]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr42,price0fr115,price0fr13,price0fr6,price0fr32,price0fr142,price0fr106,price0fr131,price0fr164,price0fr159,price0fr160,price0fr133,price0fr165,price0fr170],[6,1712612214,6662706099,1704051213,114873400,997780924,1454497656,148186710,2158950252,416900907,1633920786,(-997780924),2933155714,62875152,242406276,547687704,255422322,1364720202]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr219,price0fr177,price0fr178,price0fr179,price0fr180,price0fr14,price0fr117],[12,5997281976,125750304,27504868698,15408768152,2908995312,296373420,453282963,3864617541,858056518,9197974456,12012516028,8587291600,10329841138,(-9445348118),2796974414,510844644,484812552]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr181,price0fr136],[10,4997734980,425703870,104791920,6567149644,3762691494,858812564,5954079368,2424162760,246977850,2960196087,638054333,2436687288,4221698334,3712795954,(-6149483242),609171822,404010460]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr177,price0fr179,price0fr182,price0fr14,price0fr127,price0fr183],[10,4997734980,6567149644,3762691494,858812564,5954079368,2424162760,246977850,2960196087,638054333,2436687288,4221698334,3712795954,(-6149483242),609171822,425703870,104791920,404010460]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr8,price0fr111,price0fr16,price0fr219,price0fr177,price0fr179,price0fr233,price0fr15,price0fr129,price0fr234],[6,2998640988,255422322,18917354918,7704384076,1454497656,148186710,2158950252,11630144166,5593948828,14928828366,6006258014,4293645800,(-9887594628),1398487207,62875152,242406276,10329841138]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr20,price0fr2,price0fr3,price0fr13,price0fr6,price0fr7,price0fr184,price0fr143,price0fr185,price0fr15,price0fr129,price0fr235,price0fr56,price0fr78,price0fr236],[2,999546996,85140774,570870738,3428472554,294302508,484832552,49395570,719650084,997780924,3611015478,(-249445231),20958384,80802092,3712795954,3285811708,1717234106,997780924]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr20,price0fr2,price0fr3,price0fr13,price0fr6,price0fr7,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr56,price0fr78,price0fr238,price0fr239],[8,3998187984,340563096,2283482952,13713890216,1177210032,1939330208,197582280,2878600336,407121904,(-3434468212),858617053,83833536,323208368,13143246832,6868936424,3434468212,7425591908]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr20,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr229,price0fr16,price0fr184,price0fr185,price0fr15,price0fr129,price0fr56,price0fr79,price0fr240],[5,2498867490,212851935,1427176845,3737743724,1120641707,1856397977,1212081380,123488925,4293085265,2110849167,(-3074741621),304585911,52395960,202005230,788937362,1799125210,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr2,price0fr42,price0fr115,price0fr13,price0fr6,price0fr7,price0fr16,price0fr219,price0fr184,price0fr185,price0fr15,price0fr129,price0fr96,price0fr204,price0fr78],[5,2498867490,212851935,5164920569,1120641707,1856397977,1212081380,123488925,1799125210,2110849167,1427176845,(-3074741621),304585911,52395960,202005230,(-638239483),(-3074741621),4293085265]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr20,price0fr2,price0fr3,price0fr13,price0fr122,price0fr123,price0fr219,price0fr188,price0fr184,price0fr189,price0fr143,price0fr190,price0fr14,price0fr117,price0fr191],[54,26987768892,565876368,19470777032,15190340016,7946167716,13090478904,254205264,11856856534,31466275558,29871961770,83410609670,11348446006,90950620270,(-18038183025),2298800898,2181656484,1079475126]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr109,price0fr3,price0fr13,price0fr32,price0fr16,price0fr196,price0fr179,price0fr202,price0fr197,price0fr14,price0fr117,price0fr37,price0fr198,price0fr250,price0fr200],[32,15992751936,335334144,38891066080,4708840128,7757320832,13737872848,11498040722,5064067875,(-8544513651),9354659631,(-3991123696),1362252384,1292833472,2223471504,15154348804,44506697291,790329120]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr3,price0fr13,price0fr32,price0fr219,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr37,price0fr192,price0fr194,price0fr214,price0fr56,price0fr251],[62,30985956876,649709904,9123377748,15029809112,26617128643,13765476184,86922821797,223924706124,(-36315689151),2639363994,2504864852,4307976039,58339934807,2858288699,54408418113,88094686764,4185314728]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr20,price0fr2,price0fr3,price0fr13,price0fr32,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr37,price0fr192,price0fr214,price0fr56,price0fr252],[2,999546996,20958384,2288104844,3428472554,294302508,484832552,858617053,498890462,2613234554,(-249445231),85140774,80802092,138966969,498890462,2216124568,3285811708,49395570]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr2,price0fr3,price0fr13,price0fr7,price0fr219,price0fr184,price0fr143,price0fr190,price0fr14,price0fr117,price0fr194,price0fr214,price0fr96,price0fr204,price0fr78],[2,999546996,20958384,7662743676,294302508,484832552,719650084,5271578092,1985692324,5586838278,(-496423081),85140774,80802092,24697785,4700707354,(-1985766384),1738714474,1717234106]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr2,price0fr3,price0fr13,price0fr32,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr254,price0fr213,price0fr56,price0fr214],[18,8995922964,188625456,13199004002,2648722572,4363492968,7727553477,8179877622,22316832216,26453236614,(-4467807729),766266966,727218828,1250702721,3663472006,222280065,37681378678,6563904354]⟩,⟨[price0fr231,price0fr1,price0fr104,price0fr20,price0fr21,price0fr3,price0fr13,price0fr32,price0fr219,price0fr196,price0fr179,price0fr143,price0fr197,price0fr14,price0fr117,price0fr37,price0fr220,price0fr221],[6,2998640988,62875152,6161224412,1452350382,882907524,1454497656,2575851159,11309785506,6161094086,15554380590,11310745726,(-2230202793),255422322,242406276,416900907,3669835218,148186710]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr3,price0fr13,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr222,price0fr117],[6,2998640988,255422322,62875152,2061422090,790299132,7618342902,882907524,1454497656,148186710,2158950252,277933938,200623166,472122270,4299461022,4988112766,1044709113,242406276]⟩,⟨[price0fr231,price0fr1,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr3,price0fr13,price0fr122,price0fr32,price0fr123,price0fr188,price0fr184,price0fr189,price0fr143,price0fr117,price0fr223],[6,2998640988,255422322,62875152,2061422090,790299132,7618342902,882907524,1454497656,148186710,2158950252,277933938,200623166,472122270,4299461022,4988112766,242406276,1044709113]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr177,price0fr179,price0fr202,price0fr224,price0fr167,price0fr225],[2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,(-905005010),406114548,(-1194103386),(-999546996),80802092]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr177,price0fr179,price0fr202,price0fr168,price0fr169,price0fr225],[2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,(-905005010),406114548,(-860921054),333182332,80802092]⟩,⟨[price0fr231,price0fr76,price0fr104,price0fr20,price0fr2,price0fr21,price0fr42,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr177,price0fr179,price0fr202,price0fr226,price0fr170,price0fr225],[2,85140774,20958384,1069761200,1321098666,740322880,703478416,484832552,49395570,470204853,249445231,406114548,498890462,(-905005010),406114548,194556390,999546996,80802092]⟩]
private theorem price0frk10:FQ.allOk 17 price0frc10=true:=by decide +kernel
@[reducible] private noncomputable def price0frc11:List FQ.C:=[⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr126,price0fr14,price0fr127,price0fr128,price0fr129,price0fr130],[20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,853739740,289945340,3062167709,778668680,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr126,price0fr134,price0fr135,price0fr15,price0fr136,price0fr130],[20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,3062167709,853739740,289945340,778668680,3062167709]⟩,⟨[price0fr103,price0fr1,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr32,price0fr111,price0fr16,price0fr126,price0fr138,price0fr135,price0fr139,price0fr140,price0fr130],[20,9588386240,27176255060,14735077004,9214109324,5356840552,7463862412,4672212080,494432880,3072938378,3964897362,3034561512,8532676432,4784808424,3062167709,853739740,289945340,778668680,3062167709]⟩,⟨[price0fr103,price0fr30,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr8,price0fr111,price0fr9,price0fr106,price0fr153,price0fr154,price0fr155,price0fr156,price0fr157,price0fr130],[3,3715292990,2065803443,876513022,444665451,760718730,700831812,74164932,1055675361,38424706,744100442,361145269,1438257936,286631578,128060961,43491801,2284785078,116800302,405153366]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr32,price0fr111,price0fr16,price0fr219,price0fr126,price0fr14,price0fr127,price0fr128,price0fr129,price0fr130],[20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,851407740,209583840,3074741621,808020920,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr32,price0fr111,price0fr16,price0fr219,price0fr126,price0fr134,price0fr135,price0fr15,price0fr136,price0fr130],[20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,3074741621,851407740,209583840,808020920,3074741621]⟩,⟨[price0fr231,price0fr1,price0fr20,price0fr2,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr32,price0fr111,price0fr16,price0fr219,price0fr126,price0fr138,price0fr135,price0fr139,price0fr140,price0fr130],[20,9995469960,3479404392,17180277884,11372520024,4482566828,7425591908,4848325520,493955700,7196500840,926446460,8443396668,2229302988,4873374576,3074741621,851407740,209583840,808020920,3074741621]⟩,⟨[price0fr231,price0fr20,price0fr2,price0fr23,price0fr109,price0fr42,price0fr110,price0fr13,price0fr6,price0fr7,price0fr111,price0fr92,price0fr106,price0fr153,price0fr154,price0fr155,price0fr156,price0fr157,price0fr130],[2,570870738,1654180770,256193724,507347076,191170339,485472847,484832552,49395570,719650084,563466292,26835230,999546996,195113507,85140774,20958384,1525720102,80802092,267703342]⟩]
private theorem price0frk11:FQ.allOk 18 price0frc11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At128x65_0:Rules53 .a 128 ⟨1856333212,1750982119,-1644500558,507145820,851673963,-1358812763,0,0,479419312,10,24721644,351891787,-798233262,233610604,42686987,14497267,38933434⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 0 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 1 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.bi h.cz h.pay.floor ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 0 d0x0 d1x0
    ·rcases step53 k (35) with d2x0|d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x3 d2x0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 6 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 1 d4x0 d5x1
      ·rcases step53 k (34) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 price0frk5 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 0 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 z0x2 d0x0 d1x0 d2x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 5 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d2x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d3x1 d3x2 d3x3
     ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 2 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 z0x2 d0x0 d1x0 d2x0 d2x2 d3x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 8 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x0 d1x5 ve d2x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 18 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 19 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut uk hs g0x0 wax0 wax1 wax2 d1x0
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 price0frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 3 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 3 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 9 ζ h.q.hi h.bi h.cz h.pay.pos re ut ur ue hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 10 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut uk hs xmu y d1x0 d1x1 d2x0 d2x1 d4x0
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price0frk1 0 h.q.he.2 vr d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu y d1x0 d1x1 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (44) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av hg high.eq wax0 wax1 wax2 d0x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases step53 p (373) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 19 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 b (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 20 ζ h.q.hc h.q.hX h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (85) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 1 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 price0frk1 1 h.q.he.2 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 24 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalA64At128x65_1:Rules53 .a 128 ⟨1861387531,1714236277,-1642905854,498890462,858617053,-1357500495,0,0,499773498,1642935864,24697785,359825042,-807726815,242416276,42570387,10479192,40401046⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 11 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 12 ζ h.q.hc h.q.hi h.bi h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit re ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 26 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 0 d0x0 d1x0
    ·rcases step53 k (35) with d2x0|d2x0
     ·rcases step53 p (479) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x3 d2x0 d3x0 d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 28 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x0 d2x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 1 d4x0 d5x1
      ·rcases step53 k (34) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 price0frk5 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk7 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi ut rb ez ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut rb ez ezr erz z0x0 z0x1
  ·rcases splitGap53 h.q.hp (by decide) (15) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 0 h.q.hv.1 ez kwz z0x0 d0x0
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk9 31 ζ h.q.hc h.q.hL h.q.hK h.so h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 z0x2 d0x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d0x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 z0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 z0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 2 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 5 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.pos uk ez z0x0 z0x1 z0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 18 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 z0x2 d1x0 d2x0 d2x3 d2x5 ve
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 19 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut kwz z0x0 z0x1 z0x2 d0x0 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 20 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 z0x2 d1x1 d2x0 d2x5 ve
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.pay.pos ut uk ez kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 price0frk6 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 6 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 8 ζ h.q.hX h.q.hi h.bi h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 3 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 price0frk11 7 ζ h.q.he.1 h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 6 ζ h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 price0frk0 3 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 7 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 8 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 9 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur cm hk rv xmu y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 price0frk3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 10 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg ie la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax1 wax2 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (83) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 price0frk8 10 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (42) with d1x0|d1x0
     ·rcases step53 p (373) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 price0frk4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 19 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (399) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 20 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 21 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 22 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 23 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 price0frk2 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 price0frk10 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At128x65

section UnitLocalA64At2048x65
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At2048x65_0 {P:ℤ} (hp0:2048≤P):Rules53 .a P ⟨1864460724,1748271510,-1641936221,493870932,862838681,-1356702593,0,0,447693488,10,24683277,364648723,-804163387,2883519037,46960473,21971481,36694337⟩:=by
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
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3]
  ·linarith only[h.q.hc,h.q.hi,h.bi,h.pay.pos,h.pay.pole.1,un,ue,hmin,ezr,erz,kz,z0x0,z0x1,z0x2,z0x3,z0x4]
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,hmin,ez,ezr,erz,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,hmin,ez,ezr,z0x0,z0x1,d0x1]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,hmin,ezr,erz,hz.hw,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ezr,erz,z0x0,z0x1,d0x3]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,hmin,ezr,erz,z0x0,z0x1,d0x2,d0x3]
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·linarith only[h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,hmin,az,hz.hw,z0x0,d1x0]
    ·linarith only[d0x0,d1x0]
    ·rcases step53 k (579) with d2x0|d2x0
     ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,z0x0,z0x1,d0x3,d2x0]
     ·rcases splitMultiple53 h.hd (by decide) (128) with d3x0|d3x0
      ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d2x0,d3x0]
      ·rcases step53 k (584) with d4x0|d4x0
       ·rcases step53 p (8209) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ezr,z0x0,z0x1,d0x3,d3x0,d4x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d0x0,d0x3,d3x0,d4x0,d5x0,d6x0]
        ·rcases splitMultiple53 h.hd (by decide) (129) with d6x0|d6x0
         ·rcases step53 k (583) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d3x0,d7x0]
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x1,d5x0,d6x0,d7x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d4x0,d6x0]
       ·rcases splitMultiple53 hwke (by decide) (258) with d5x0|d5x0
        ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x3,d1x0,d4x0,d5x0]
        ·rcases splitMultiple53 h4 (by decide) (129) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,z0x0,z0x1,d0x3,d1x0,d4x0,d5x0,d6x0]
         ·rcases step53 k (588) with d7x0|d7x0
          ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d6x0,d7x0]
          ·rcases splitMultiple53 h.hd (by decide) (130) with d8x0|d8x0
           ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d7x0,d8x0]
           ·rcases step53 k (593) with d9x0|d9x0
            ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d8x0,d9x0]
            ·rcases splitMultiple53 hwke (by decide) (262) with d10x0|d10x0
             ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,un,ezr,z0x0,z0x1,d0x3,d1x0,d9x0,d10x0]
             ·rcases splitMultiple53 h4 (by decide) (131) with d11x0|d11x0
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,un,uv,ez,z0x0,z0x1,d0x3,d1x0,d9x0,d10x0,d11x0]
              ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x3,d1x0,d11x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,hmin,ez,ezr,erz,z0x0,z0x1,d0x3]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.pay.pole.1,ut,rb,hmin,ez,ezr,erz,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,rb,hmin,ezr,erz,z0x0,z0x1]
  ·rcases splitMultiple53 hwke (by decide) (-1) with d0x0|d0x0
   ·linarith only[h.q.hv.1,ez,kwz,d0x0]
   ·rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x0]
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d1x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ay,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d4x1,d5x0,d6x0]
        ·rcases step53 w (0) with d6x0|d6x0
         ·linarith only[h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d0x0,d2x0,d3x0,d6x0]
         ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,ez,z0x0,z0x1,z0x2,d3x0,d6x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d2x0,d3x0,d4x1,d4x2,d4x3]
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·linarith only[d3x1,d4x0]
       ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hmin,ez,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d3x2,d4x2]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d1x0,d2x0,d2x3,d2x5,ve]
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,hmin,kwz,z0x0,z0x1,z0x2,d0x0,d1x0,d2x0]
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      linarith only[h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,hmin,z0x0,z0x1,z0x2,d1x0,d1x1,d2x0,d2x5,ve]
  ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,hmin,ez,kwz,z0x0,z0x1,z0x2]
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
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,hmin,hg,ie,z0x1,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x0,z0x1,d0x0]
  ·rcases hf with d0x0|d0x0
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,ie,z0x0,z0x2,d0x0]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,z0x1,z0x2,d0x0]
  ·linarith only[h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hmin,ie,gr,her,z0x0,z0x1,z0x2]
  ·linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hmin,ie,gr,her,hw,z0x0,z0x1]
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
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hmin,hg,hk,lmu,xmu,wax0,wax1,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hs,wax0,wax1,wax2,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,wax0,wax1,wax2,wax3,d0x0]
   ·rcases nu with d0x0|d0x0
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hmin,hg,hk,lmu,xmu,wax0,wax3,d0x0]
    ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hmin,hg,hk,hs,lmu,xmu,wax0,wax3,d0x0]
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·linarith only[h.q.hc,h.q.hi,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,hmin,hs,g0x0,wax0,wax1,wax2,d1x0]
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·linarith only[h.q.he.2,vr,d1x0]
     ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hmin,hk,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·linarith only[h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hmin,hs,lmu,xmu,g0x0,y,d0x0]
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·linarith only[h.q.he.2,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.pos,ut,uv,cm,hmin,hk,hs,lmu,xmu,g0x0,y,d0x0,d1x0]
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·linarith only[hmin,g0x0,d2x0]
     ·linarith only[h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hmin,hk,hs,rv,xmu,g0x0,y,d1x0,d1x1,d2x1]
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·linarith only[h.q.hi,h.bi,h.cz,h.pay.pos,re,ut,ur,ue,cm,hmin,hk,xmu,y,d1x0,d1x1,d2x0,d3x0,d4x0]
       ·linarith only[h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,cm,hmin,hs,xmu,y,d1x0,d1x1,d2x0,d4x0]
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·linarith only[h.q.he.2,vr,d4x0]
       ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,cm,hmin,hk,xmu,y,d1x0,d1x1,d2x0,d3x0,d3x5,d4x0]
     ·linarith only[h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hmin,hk,rv,xmu,y,d1x0,d1x1,d2x1]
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
   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,hw,high.eq,wax0,wax1,wax2]
   ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1]
   ·linarith only[h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2,wax3]
   ·linarith only[h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,hg,la,high.eq,wax0,wax1,wax2]
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,ut,hmin,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3]
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (1365) with d2x0|d2x0
      ·linarith only[h.q.he.2,h.q.ha,hmin,hg,lm,d0x1,d1x0,d2x0]
      ·rcases splitMultiple53 hkpe (by decide) (427) with d3x0|d3x0
       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d2x0,d3x0]
       ·rcases splitMultiple53 hgap (by decide) (342) with d4x0|d4x0
        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0]
        ·rcases splitMultiple53 hwke (by decide) (2226) with d5x0|d5x0
         ·rcases splitMultiple53 htri (by decide) (-1) with d6x0|d6x0
          ·linarith only[h.q.he.2,h.q.ha,lm,d0x1,d1x0,d6x0]
          ·linarith only[h.q.he.2,high.eq,g0x0,wax0,d4x0,d5x0,d6x0]
         ·rcases splitMultiple53 hgre (by decide) (1) with d6x0|d6x0
          ·rcases splitMultiple53 h.hd (by decide) (128) with d7x0|d7x0
           ·linarith only[high.eq,g0x0,wax0,d4x0,d5x0,d7x0]
           ·rcases splitMultiple53 hgap (by decide) (344) with d8x0|d8x0
            ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d7x0,d8x0]
            ·rcases splitMultiple53 hkpe (by decide) (431) with d9x0|d9x0
             ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d6x0,d8x0,d9x0]
             ·rcases splitMultiple53 hgap (by decide) (345) with d10x0|d10x0
              ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d9x0,d10x0]
              ·rcases splitMultiple53 hwke (by decide) (2246) with d11x0|d11x0
               ·linarith only[high.eq,g0x0,wax0,d6x0,d10x0,d11x0]
               ·rcases splitMultiple53 h.hd (by decide) (129) with d12x0|d12x0
                ·linarith only[high.eq,g0x0,wax0,d10x0,d11x0,d12x0]
                ·rcases step53 k (1733) with d13x0|d13x0
                 ·linarith only[h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d12x0,d13x0]
                 ·rcases splitMultiple53 hwke (by decide) (2253) with d14x0|d14x0
                  ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x3,d1x0,d13x0,d14x0]
                  ·rcases splitMultiple53 h4 (by decide) (780) with d15x0|d15x0
                   ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d13x0,d14x0,d15x0]
                   ·rcases splitMultiple53 hkpe (by decide) (434) with d16x0|d16x0
                    ·linarith only[h.q.hi,h.q.ha,lm,high.eq,high.w2,g0x0,wax0,d0x1,d15x0,d16x0]
                    ·rcases splitGap53 h.q.hp (by decide) (694) with d17x0|d17x0
                     ·linarith only[h.q.he.2,hg,high.eq,wax0,d15x0,d16x0,d17x0]
                     ·rcases splitMultiple53 hwke (by decide) (2259) with d18x0|d18x0
                      ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d17x0,d18x0]
                      ·rcases splitMultiple53 hkpe (by decide) (435) with d19x0|d19x0
                       ·linarith only[h.q.hi,h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d18x0,d19x0]
                       ·rcases splitMultiple53 hgap (by decide) (348) with d20x0|d20x0
                        ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d19x0,d20x0]
                        ·rcases splitMultiple53 hkpe (by decide) (436) with d21x0|d21x0
                         ·linarith only[h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d1x0,d6x0,d20x0,d21x0]
                         ·rcases splitMultiple53 hgap (by decide) (349) with d22x0|d22x0
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d21x0,d22x0]
                          ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d6x0,d22x0]
          ·linarith only[h.q.he.2,h.q.ha,lm,high.eq,high.w2,d0x1,d6x0]
     ·linarith only[h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1]
    ·linarith only[h.q.hc,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
    ·linarith only[h.q.hc,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,hmin,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3]
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·try simp only at y7
     linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax0,wax1]
    ·linarith only[h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,hmin,lm,high.eq,high.w2,g0x0,wax1,ge8]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,hmin,lm,la,high.eq,high.w2,g0x0,y]
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   linarith only[h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hmin,lm,la,high.eq,high.w2,g0x0,g0x1,y]
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end UnitLocalA64At2048x65
end ProofsLocalA64At2048x65

section ProofsLocalA64At64x65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18650133 (.sub (.v 0) (.v 1))) (.mul 17480972 (.v 1))) (.mul (-16417866) (.v 2))) (.mul 4930079 (.v 3))) (.mul 8636101 (.sub (.v 4) (.v 5)))) (.mul 8635801 (.v 6))) (.mul 5406240 (.v 7))) (.mul 246812 (.v 8))) (.mul 3655024 (.v 9))) (.mul 2601200 (.v 10))) (.mul 398850 (.v 11))) (.mul 25955 (.v 12))) (.mul 433533 (.v 13))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr4:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr6:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 14))
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr8:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr9:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr10:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr11:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 14)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr16:FQ.R:=.le (.k 64) (.v 10)
private noncomputable def Bfr17:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def Bfr18:FQ.R:=.le (.neg (.k 64)) (.v 11)
private noncomputable def Bfr19:FQ.R:=.le (.mul (-2) (.k 64)) (.v 12)
private noncomputable def Bfr20:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr21:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr22:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def Bfr23:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr24:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def Bfr25:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 14)) (.v 0))
private noncomputable def Bfr26:FQ.R:=.le (.sub (.mul 2 (.v 14)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def Bfr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.k 64)
private noncomputable def Bfr28:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def Bfr29:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr30:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def Bfr31:FQ.R:=.le (.v 14) (.add (.v 4) (.v 0))
private noncomputable def Bfr32:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def Bfr33:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def Bfr34:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 15)) (.v 0))
private noncomputable def Bfr35:FQ.R:=.le (.v 15) (.add (.v 4) (.v 0))
private noncomputable def Bfr36:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.k 64)
private noncomputable def Bfr37:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr38:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def Bfr39:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr40:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr41:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 15)))
private noncomputable def Bfr42:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def Bfr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def Bfr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 15))))) (.mul 2 (.v 8))
private noncomputable def Bfr45:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr46:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def Bfr47:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 15))) (.mul 2 (.v 14))
private noncomputable def Bfr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def Bfr49:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 15))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def Bfr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr51:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def Bfr52:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 8) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr53:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 14))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 8))
private noncomputable def Bfr54:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def Bfr55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr56:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def Bfr57:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr58:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def Bfr59:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 15))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 8))
private noncomputable def Bfr60:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 14))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 8) (.mul 8 (.v 9))) (.mul 4 (.v 5))))
private noncomputable def Bfr61:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14)))
private noncomputable def Bfr62:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr63:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.neg (.k 64))
private noncomputable def Bfr64:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def Bfr65:FQ.R:=.le (.v 14) (.neg (.k 1))
private noncomputable def Bfr66:FQ.R:=.le (.v 2) (.add (.v 3) (.v 14))
private noncomputable def Bfr67:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr68:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 14)) (.v 0))
private noncomputable def Bfr69:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))) (.mul (-2) (.k 64))
private noncomputable def Bfr70:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 14))))) (.v 13)
private noncomputable def Bfr71:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18650133 (.sub (.v 0) (.v 1))) (.mul 17480972 (.v 1))) (.mul (-16417866) (.v 2))) (.mul 4930079 (.v 3))) (.mul 8636101 (.sub (.v 4) (.v 5)))) (.mul 8635801 (.v 6))) (.mul 5406240 (.v 7))) (.mul 50 (.v 6))) (.mul 246812 (.v 8))) (.mul 3655024 (.v 9))) (.mul (-8176213) (.v 10))) (.mul 2601200 (.v 11))) (.mul 398850 (.v 12))) (.mul 25955 (.v 13))) (.mul 433533 (.v 14))) (.k 0)
private noncomputable def Bfr72:FQ.R:=.le (.mul (-2) (.k 64)) (.v 13)
private noncomputable def Bfr73:FQ.R:=.le (.sub (.v 10) (.k 64)) (.v 7)
private noncomputable def Bfr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr75:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))))) (.v 14)
private noncomputable def Bfr76:FQ.R:=.le (.sub (.mul 2 (.v 10)) (.v 0)) (.v 4)
private noncomputable def Bfr77:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr78:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 16))
private noncomputable def Bfr79:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def Bfr80:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 0)
private noncomputable def Bfr81:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))))) (.v 14)
private noncomputable def Bfr82:FQ.R:=.le (.add (.mul 2 (.v 10)) (.v 15)) (.add (.v 16) (.v 4))
private noncomputable def Bfr83:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 15))
private noncomputable def Bfr84:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def Bfr85:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def Bfr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.k 64)
private noncomputable def Bfr87:FQ.R:=.le (.v 10) (.v 4)
private noncomputable def Bfr88:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 2 (.k 64))
private noncomputable def Bfr89:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 8)
private noncomputable def Bfr90:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def Bfr91:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def Bfr92:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def Bfr93:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15)))
private noncomputable def Bfr94:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 16))
private noncomputable def Bfr95:FQ.R:=.le (.neg (.k 64)) (.v 13)
private noncomputable def Bfr96:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def Bfr97:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def Bfr98:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 10))) (.v 16)) (.v 4))) (.v 17)
private noncomputable def Bfr99:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 15))
private noncomputable def Bfr100:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def Bfr101:FQ.R:=.le (.sub (.mul 4 (.v 10)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr102:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def Bfr103:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def Bfr104:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def Bfr105:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def Bfr106:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def Bfr107:FQ.R:=.le (.k 64) (.v 13)
private noncomputable def Bfr108:FQ.R:=.le (.mul 7 (.k 64)) (.v 14)
private noncomputable def Bfr109:FQ.R:=.le (.v 16) (.mul 3 (.k 64))
private noncomputable def Bfr110:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr111:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr112:FQ.R:=.eq (.v 10) (.k 64)
private noncomputable def Bfr113:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def Bfr114:FQ.R:=.le (.mul 3 (.k 64)) (.v 13)
private noncomputable def Bfr115:FQ.R:=.le (.mul 15 (.k 64)) (.v 14)
private noncomputable def Bfr116:FQ.R:=.le (.mul 3 (.v 16)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr117:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def Bfr118:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 13)
private noncomputable def Bfr119:FQ.R:=.le (.mul 2 (.k 64)) (.v 10)
private noncomputable def Bfr120:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def Bfr121:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def Bfr122:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 13)
private noncomputable def Bfr123:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def Bfr124:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 10)) (.k 64))
private noncomputable def Bfr125:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def Bfr126:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def Bfr127:FQ.R:=.le (.mul 4 (.v 10)) (.v 12)
private noncomputable def Bfr128:FQ.R:=.le (.mul 4 (.v 10)) (.v 16)
private noncomputable def Bfr129:FQ.R:=.eq (.v 7) (.v 10)
private noncomputable def Bfr130:FQ.R:=.eq (.v 10) (.mul 3 (.k 64))
private noncomputable def Bfr131:FQ.R:=.le (.mul 2 (.v 10)) (.mul 3 (.v 7))
private noncomputable def Bfr132:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr133:FQ.R:=.le (.mul 4 (.k 64)) (.v 7)
private noncomputable def Bfr134:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr135:FQ.R:=.le (.k 64) (.v 5)
private noncomputable def Bfr136:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr137:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 4))
private noncomputable def Bfr138:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 64))
private noncomputable def Bfr139:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 64))
private noncomputable def Bfr140:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 16)
private noncomputable def Bfr141:FQ.R:=.eq (.v 16) (.sub (.add (.mul 2 (.v 10)) (.v 15)) (.v 4))
private noncomputable def Bfr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 2 (.k 64))
private noncomputable def Bfr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 3 (.k 64))
private noncomputable def Bfr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 4 (.k 64))
private noncomputable def Bfr145:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def Bfr146:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def Bfr147:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def Bfr148:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 16)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def Bfr149:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 5 (.k 64))
private noncomputable def Bfr150:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def Bfr151:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def Bfr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 5 (.k 64))
private noncomputable def Bfr153:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr154:FQ.R:=.eq (.v 15) (.sub (.add (.mul 2 (.v 10)) (.v 16)) (.v 4))
private noncomputable def Bfr155:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def Bfr156:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def Bfr157:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def Bfr158:FQ.R:=.le (.v 15) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr159:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 15))) (.mul 6 (.k 64))
private noncomputable def Bfr160:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 18 (.v 9))) (.mul 10 (.v 5))) (.v 8)
private noncomputable def Bfr161:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr162:FQ.R:=.le (.k 64) (.v 4)
private noncomputable def Bfr163:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def Bfr164:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 2))
private noncomputable def Bfr165:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 6)) (.v 3)) (.v 5))
private noncomputable def Bfr166:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def Bfr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16))) (.mul 6 (.k 64))
private noncomputable def Bfr168:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def Bfr169:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 8))
private noncomputable def Bfr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def Bfr171:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def Bfr172:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr173:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 4)) (.v 6)) (.v 2))
private noncomputable def Bfr174:FQ.R:=.le (.v 5) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr175:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def Bfr176:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr177:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def Bfr178:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr179:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr180:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def Bfr181:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr182:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def Bfr183:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def Bfr184:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.v 6)) (.v 16))
private noncomputable def Bfr186:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 8))
private noncomputable def Bfr187:FQ.R:=.le (.v 8) (.k 189)
private noncomputable def Bfr188:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def Bfr189:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 8)
private noncomputable def Bfr190:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 15)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr191:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 15))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def Bfr192:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def Bfr193:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr194:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 5))))
private noncomputable def Bfr195:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 3))
private noncomputable def Bfr196:FQ.R:=.eq (.v 5) (.k 64)
private noncomputable def Bfr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def Bfr198:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr199:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def Bfr200:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def Bfr201:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr202:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 8))
private noncomputable def Bfr203:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def Bfr204:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr205:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr206:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr207:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 10))))
private noncomputable def Bfr208:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 16)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def Bfr209:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 8)
private noncomputable def Bfr210:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 16))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 8)
private noncomputable def Bfr211:FQ.R:=.le (.v 16) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr212:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def Bfr213:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 16)))
private noncomputable def Bfr214:FQ.R:=.eq (.v 10) (.mul 2 (.k 64))
private noncomputable def Bfr215:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def Bfr216:FQ.R:=.le (.mul 4 (.k 64)) (.v 10)
private noncomputable def Bfr217:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1452297203 (.sub (.v 0) (.v 1))) (.mul 1754129611 (.v 1))) (.mul (-1647478201) (.v 2))) (.mul 510369286 (.v 3))) (.mul 850900773 (.sub (.v 4) (.v 5)))) (.mul (-1361263040) (.v 6))) (.mul (-12191001) (.sub (.v 7) (.v 5)))) (.mul 554642103 (.v 8))) (.mul 24766195 (.v 9))) (.mul 139784649 (.v 10))) (.mul 266238200 (.v 11))) (.mul 35239227 (.v 12))) (.mul 44371367 (.v 13))) (.k 0)
private noncomputable def Bfr218:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr219:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr220:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def Bfr221:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr222:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def Bfr223:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def Bfr224:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr225:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr226:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr227:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr228:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr229:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def Bfr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr231:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr232:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def Bfr233:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr234:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr235:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr236:FQ.R:=.le (.v 7) (.add (.add (.mul 2 (.v 3)) (.v 0)) (.k 1))
private noncomputable def Bfr237:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr238:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def Bfr239:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def Bfr240:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def Bfr241:FQ.R:=.le (.v 7) (.k 3)
private noncomputable def Bfr242:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr243:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def Bfr244:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr245:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr246:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def Bfr247:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def Bfr248:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr249:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def Bfr250:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr251:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr252:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr253:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr254:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def Bfr255:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def Bfr256:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr257:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def Bfr258:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr259:FQ.R:=.le (.v 4) (.k 16)
private noncomputable def Bfr260:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def Bfr261:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul 2 (.k 0))
private noncomputable def Bfr262:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 4)
private noncomputable def Bfr263:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr264:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr265:FQ.R:=.le (.add (.sub (.v 14) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr266:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def Bfr267:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def Bfr268:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr269:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr270:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def Bfr271:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def Bfr272:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr273:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr274:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def Bfr275:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr276:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def Bfr277:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def Bfr278:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1452297203 (.sub (.v 0) (.v 1))) (.mul 1754129611 (.v 1))) (.mul (-1647478201) (.v 2))) (.mul 510369286 (.v 3))) (.mul 850900773 (.sub (.v 4) (.v 5)))) (.mul (-1361263040) (.v 6))) (.mul (-12191001) (.sub (.v 7) (.v 5)))) (.mul 554642103 (.v 8))) (.mul 2199970842 (.v 6))) (.mul 24766195 (.v 9))) (.mul 139784649 (.v 10))) (.mul (-806519407) (.v 11))) (.mul 266238200 (.v 12))) (.mul 35239227 (.v 13))) (.mul 44371367 (.v 14))) (.k 0)
private noncomputable def Bfr279:FQ.R:=.le (.sub (.v 11) (.k 64)) (.v 8)
private noncomputable def Bfr280:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def Bfr281:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def Bfr282:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr283:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def Bfr284:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr285:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def Bfr286:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr287:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def Bfr288:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def Bfr289:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def Bfr290:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def Bfr291:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr292:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr293:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def Bfr294:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr295:FQ.R:=.le (.v 15) (.k 64)
private noncomputable def Bfr296:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def Bfr297:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def Bfr298:FQ.R:=.le (.v 15) (.mul 2 (.k 64))
private noncomputable def Bfr299:FQ.R:=.le (.v 15) (.mul 3 (.k 64))
private noncomputable def Bfr300:FQ.R:=.eq (.v 11) (.k 64)
private noncomputable def Bfr301:FQ.R:=.le (.mul 4 (.k 64)) (.v 13)
private noncomputable def Bfr302:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr303:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 13)
private noncomputable def Bfr304:FQ.R:=.le (.mul 2 (.k 64)) (.v 11)
private noncomputable def Bfr305:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 13)
private noncomputable def Bfr306:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 15))) (.v 14)
private noncomputable def Bfr307:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def Bfr308:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def Bfr309:FQ.R:=.le (.mul 4 (.v 11)) (.v 15)
private noncomputable def Bfr310:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def Bfr311:FQ.R:=.eq (.v 11) (.mul 3 (.k 64))
private noncomputable def Bfr312:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def Bfr313:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def Bfr314:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr315:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def Bfr316:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr317:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def Bfr318:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def Bfr319:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def Bfr320:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def Bfr321:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def Bfr322:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def Bfr323:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def Bfr324:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def Bfr325:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr326:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def Bfr327:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr328:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr329:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def Bfr330:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def Bfr331:FQ.R:=.eq (.v 6) (.k 64)
private noncomputable def Bfr332:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def Bfr333:FQ.R:=.le (.v 2) (.k 52)
private noncomputable def Bfr334:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def Bfr335:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def Bfr336:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr337:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def Bfr338:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 3)
private noncomputable def Bfr339:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr340:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 1)) (.mul 4 (.v 4))) (.k 34)) (.mul 31 (.v 0))) (.v 7)) (.v 3)) (.v 5)
private noncomputable def Bfr341:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 2))
private noncomputable def Bfr342:FQ.R:=.le (.mul 5 (.v 4)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 2))) (.mul 2 (.v 3))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr343:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 6 (.k 64))
private noncomputable def Bfr344:FQ.R:=.le (.add (.k 52) (.k 1)) (.v 1)
private noncomputable def Bfr345:FQ.R:=.le (.v 5) (.k 27)
private noncomputable def Bfr346:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr347:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def Bfr348:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def Bfr349:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 2)
private noncomputable def Bfr350:FQ.R:=.le (.v 1) (.k 53)
private noncomputable def Bfr351:FQ.R:=.le (.add (.k 27) (.k 1)) (.v 9)
private noncomputable def Bfr352:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def Bfr353:FQ.R:=.le (.v 7) (.add (.k 1) (.sub (.v 7) (.v 8)))
private noncomputable def Bfr354:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr355:FQ.R:=.le (.sub (.v 7) (.v 8)) (.mul 2 (.k 1))
private noncomputable def Bfr356:FQ.R:=.le (.sub (.v 5) (.v 6)) (.v 5)
private noncomputable def Bfr357:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def Bfr358:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 5) (.v 6))
private noncomputable def Bfr359:FQ.R:=.le (.v 2) (.k 44)
private noncomputable def Bfr360:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr361:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def Bfr362:FQ.R:=.le (.v 9) (.k 48)
private noncomputable def Bfr363:FQ.R:=.le (.add (.k 48) (.k 1)) (.v 9)
private noncomputable def Bfr364:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def Bfr365:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def Bfr366:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def Bfr367:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def Bfr368:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 4))
private noncomputable def Bfr369:FQ.R:=.le (.v 9) (.k 97)
private noncomputable def Bfr370:FQ.R:=.le (.add (.k 97) (.k 1)) (.v 9)
private noncomputable def Bfr371:FQ.R:=.le (.mul 5 (.v 5)) (.add (.add (.sub (.add (.mul 4 (.v 6)) (.mul 4 (.v 3))) (.mul 2 (.v 4))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr372:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 3)
private noncomputable def Bfr373:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr374:FQ.R:=.le (.mul 4 (.add (.k 4) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr375:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr376:FQ.R:=.le (.k 64) (.v 3)
private noncomputable def Bfr377:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def Bfr378:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 6 (.k 64))
private noncomputable def Bfr379:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def Bfr380:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 0)
private noncomputable def Bfr381:FQ.R:=.le (.v 1) (.k 44)
private noncomputable def Bfr382:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def Bfr383:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def Bfr384:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def Bfr385:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def Bfr386:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def Bfr387:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def Bfr388:FQ.R:=.le (.v 9) (.k 189)
private noncomputable def Bfr389:FQ.R:=.le (.add (.k 189) (.k 1)) (.v 9)
private noncomputable def Bfr390:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr391:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr392:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr393:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def Bfr394:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr395:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr396:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr397:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr398:FQ.R:=.eq (.v 11) (.mul 2 (.k 64))
private noncomputable def Bfr399:FQ.R:=.le (.mul 4 (.k 64)) (.v 11)
private noncomputable def Bfr400:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1725229676 (.sub (.v 0) (.v 1))) (.mul 1794706506 (.v 1))) (.mul (-1685865437) (.v 2))) (.mul 608532641 (.v 3))) (.mul 784325943 (.sub (.v 4) (.v 5)))) (.mul (-1392851564) (.v 6))) (.mul (-112748181) (.sub (.v 7) (.v 5)))) (.mul 337606866 (.v 8))) (.mul 25340531 (.v 9))) (.mul 146111763 (.v 10))) (.mul 172419405 (.v 11))) (.mul 37982553 (.v 12))) (.mul 43158829 (.v 13))) (.mul 28734901 (.v 14))) (.k 0)
private noncomputable def Bfr401:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def Bfr402:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr403:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr404:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr405:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr406:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def Bfr407:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr408:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr409:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr410:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def Bfr411:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr412:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr413:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def Bfr414:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def Bfr415:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def Bfr416:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr417:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr418:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr419:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr420:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1725229676 (.sub (.v 0) (.v 1))) (.mul 1794706506 (.v 1))) (.mul (-1685865437) (.v 2))) (.mul 608532641 (.v 3))) (.mul 784325943 (.sub (.v 4) (.v 5)))) (.mul (-1392851564) (.v 6))) (.mul (-112748181) (.sub (.v 7) (.v 5)))) (.mul 337606866 (.v 8))) (.mul 1602696667 (.v 6))) (.mul 25340531 (.v 9))) (.mul 146111763 (.v 10))) (.mul (-712422213) (.v 11))) (.mul 172419405 (.v 12))) (.mul 37982553 (.v 13))) (.mul 43158829 (.v 14))) (.mul 28734901 (.v 15))) (.k 0)
private noncomputable def Bfr421:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def Bfr422:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr423:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def Bfr424:FQ.R:=.le (.mul (-6) (.k 64)) (.v 15)
private noncomputable def Bfr425:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def Bfr426:FQ.R:=.le (.neg (.k 64)) (.v 14)
private noncomputable def Bfr427:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def Bfr428:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr429:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr430:FQ.R:=.le (.mul 0 (.k 64)) (.v 15)
private noncomputable def Bfr431:FQ.R:=.le (.k 64) (.v 14)
private noncomputable def Bfr432:FQ.R:=.le (.mul 7 (.k 64)) (.v 15)
private noncomputable def Bfr433:FQ.R:=.le (.mul 15 (.k 64)) (.v 15)
private noncomputable def Bfr434:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 13)
private noncomputable def Bfr435:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 14)
private noncomputable def Bfr436:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def Bfr437:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 14)
private noncomputable def Bfr438:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def Bfr439:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 64))
private noncomputable def Bfr440:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def Bfr441:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def Bfr442:FQ.R:=.le (.mul 3 (.k 64)) (.v 15)
private noncomputable def Bfr443:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def Bfr444:FQ.R:=.le (.add (.mul 3 (.sub (.v 9) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 8))))
private noncomputable def Bfr445:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def Bfr446:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def Bfr447:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def Bfr448:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 18 (.v 7))) (.mul 10 (.v 3))) (.v 6)
private noncomputable def Bfr449:FQ.R:=.le (.sub (.v 2) (.v 4)) (.mul 2 (.k 21))
private noncomputable def Bfr450:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 5))
private noncomputable def Bfr451:FQ.R:=.le (.v 6) (.k 86)
private noncomputable def Bfr452:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr453:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def Bfr454:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def Bfr455:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def Bfr456:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def Bfr457:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def Bfr458:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def Bfr459:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def Bfr460:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr461:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def Bfr462:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def Bfr463:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def Bfr464:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def Bfr465:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr466:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def Bfr467:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr468:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def Bfr469:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def Bfr470:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def Bfr471:FQ.R:=.le (.mul (-4) (.k 64)) (.v 15)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr125,Bfr126],[1,1]⟩,⟨[Bfr178,Bfr179],[1,1]⟩,⟨[Bfr179,Bfr178],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr183,Bfr179,Bfr184],[1,1,1]⟩,⟨[Bfr266,Bfr178,Bfr267],[1,2,1]⟩,⟨[Bfr178,Bfr266,Bfr267],[2,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc2:List FQ.C:=[⟨[Bfr376,Bfr377,Bfr378,Bfr379,Bfr380,Bfr381],[8,(-4),1,4,4,8]⟩]
private theorem Bfrk2:FQ.allOk 5 Bfrc2=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc3:List FQ.C:=[⟨[Bfr172,Bfr3,Bfr204,Bfr205,Bfr176,Bfr206],[2,1,1,1,(-3),1]⟩,⟨[Bfr5,Bfr237,Bfr253,Bfr254,Bfr255],[4,4,4,1,4]⟩,⟨[Bfr5,Bfr161,Bfr10,Bfr162,Bfr327,Bfr163,Bfr166],[3,2,3,4,1,1,6]⟩,⟨[Bfr172,Bfr5,Bfr161,Bfr162,Bfr163,Bfr175,Bfr352],[5,3,3,4,1,6,3]⟩]
private theorem Bfrk3:FQ.allOk 6 Bfrc3=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc4:List FQ.C:=[⟨[Bfr5,Bfr161,Bfr10,Bfr162,Bfr163,Bfr164,Bfr165,Bfr166],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr172,Bfr161,Bfr162,Bfr173,Bfr174,Bfr175,Bfr176,Bfr177],[3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[Bfr347,Bfr348,Bfr196,Bfr343,Bfr175,Bfr349,Bfr178,Bfr350],[4,12,8,(-3),4,4,12,12]⟩,⟨[Bfr5,Bfr356,Bfr162,Bfr327,Bfr163,Bfr357,Bfr358,Bfr359],[3,3,4,3,1,2,3,8]⟩,⟨[Bfr5,Bfr328,Bfr371,Bfr331,Bfr332,Bfr200,Bfr372,Bfr373],[20,20,4,16,(-5),20,4,12]⟩,⟨[Bfr5,Bfr161,Bfr2,Bfr135,Bfr347,Bfr348,Bfr382,Bfr166],[3,3,5,6,1,(-1),1,9]⟩,⟨[Bfr172,Bfr161,Bfr135,Bfr348,Bfr204,Bfr175,Bfr176,Bfr177],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem Bfrk4:FQ.allOk 7 Bfrc4=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr20,Bfr21,Bfr2,Bfr5,Bfr134,Bfr135,Bfr136,Bfr137,Bfr138],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr20,Bfr21,Bfr2,Bfr5,Bfr134,Bfr135,Bfr136,Bfr137,Bfr139],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr20,Bfr21,Bfr2,Bfr5,Bfr134,Bfr135,Bfr137,Bfr146,Bfr147],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr193,Bfr194,Bfr195,Bfr196,Bfr197,Bfr198,Bfr199,Bfr200],[14,4,12,8,(-3),6,6,12]⟩,⟨[Bfr5,Bfr236,Bfr237,Bfr238,Bfr239,Bfr10,Bfr240,Bfr241,Bfr242],[82,40,82,(-10),1,60,2,40,87]⟩,⟨[Bfr4,Bfr161,Bfr238,Bfr239,Bfr10,Bfr240,Bfr176,Bfr244,Bfr245],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[Bfr20,Bfr21,Bfr1,Bfr5,Bfr314,Bfr315,Bfr316,Bfr317,Bfr318],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr20,Bfr21,Bfr1,Bfr5,Bfr314,Bfr315,Bfr316,Bfr317,Bfr319],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr20,Bfr21,Bfr1,Bfr5,Bfr314,Bfr315,Bfr317,Bfr323,Bfr147],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr5,Bfr161,Bfr328,Bfr329,Bfr330,Bfr331,Bfr332,Bfr333],[12,8,4,4,12,8,(-3),12]⟩,⟨[Bfr340,Bfr341,Bfr342,Bfr331,Bfr343,Bfr175,Bfr344,Bfr345,Bfr178],[3,3,1,10,1,5,28,3,98]⟩,⟨[Bfr193,Bfr329,Bfr330,Bfr331,Bfr332,Bfr198,Bfr199,Bfr200],[14,4,12,8,(-3),6,6,12]⟩]
private theorem Bfrk5:FQ.allOk 8 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr5,Bfr353,Bfr328,Bfr329,Bfr330,Bfr331,Bfr332,Bfr354,Bfr200,Bfr355],[3,1,3,1,4,4,(-1),2,4,1]⟩,⟨[Bfr193,Bfr458,Bfr459,Bfr332,Bfr460,Bfr461,Bfr199,Bfr462,Bfr463,Bfr464],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem Bfrk6:FQ.allOk 9 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr444,Bfr445,Bfr446,Bfr447,Bfr448,Bfr449,Bfr349,Bfr417,Bfr450,Bfr178,Bfr451],[55,180,140,(-30),3,70,40,78,54,165,3]⟩]
private theorem Bfrk7:FQ.allOk 10 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr217,Bfr8,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr10,Bfr132,Bfr11,Bfr218,Bfr67,Bfr219,Bfr14,Bfr15],[2,1109284206,784411915,603664816,532476400,49532390,279569298,602357627,1075061917,602357627,1045106536,14038,(-1020724534),70478454,88742734]⟩,⟨[Bfr217,Bfr8,Bfr3,Bfr5,Bfr9,Bfr7,Bfr10,Bfr132,Bfr11,Bfr218,Bfr67,Bfr219,Bfr14,Bfr220,Bfr17],[2,1109284206,784411915,603664816,49532390,279569298,602357627,1075061917,602357627,1045106536,14038,(-1020724534),70478454,532476400,88742734]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr256,Bfr5,Bfr13,Bfr9,Bfr221,Bfr257,Bfr28,Bfr50,Bfr224,Bfr258,Bfr259],[4,2218568412,140956908,3718947664,2090241148,1207329632,1064952800,99064780,1677419544,12191001,177485468,6589912804,1118280948,5445052160,2090213072]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr256,Bfr5,Bfr13,Bfr9,Bfr221,Bfr257,Bfr28,Bfr50,Bfr224,Bfr258,Bfr263],[4,2218568412,140956908,5809160736,28076,1207329632,1064952800,99064780,1677419544,(-510362267),177485468,6589912804,1118280948,5445052160,2090213072]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr20,Bfr5,Bfr134,Bfr13,Bfr9,Bfr221,Bfr227,Bfr257,Bfr28,Bfr224,Bfr264],[4,2218568412,140956908,3086620618,6658679210,3929869750,2722540118,1064952800,99064780,1677419544,2358431542,850900773,177485468,1118280948,6077379206]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr9,Bfr257,Bfr28,Bfr50,Bfr57,Bfr258,Bfr268],[3,1663926309,105717681,1045099517,2789210748,1428057511,522560287,798714600,74298585,(-121496821),133114101,2852193455,1677421422,3038689603,419353947]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr9,Bfr23,Bfr62,Bfr257,Bfr28,Bfr50,Bfr258,Bfr268],[4,2218568412,140956908,2090213072,3718947664,1207329632,1064952800,99064780,146320748,2090241148,12191001,177485468,6589912804,3354839088,559138596]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr257,Bfr28,Bfr55,Bfr272,Bfr57,Bfr273,Bfr1],[4,2218568412,140956908,5809188812,1207329632,1064952800,99064780,559138596,850900773,177485468,6589912804,2722540118,3354839088,5445052160,6077379206]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr67,Bfr257,Bfr28,Bfr55,Bfr57,Bfr273,Bfr274],[4,2218568412,140956908,3718947664,1207329632,1064952800,99064780,559138596,2090241148,850900773,177485468,(-945408580),3354839088,5445052160,3354839088]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr5,Bfr9,Bfr221,Bfr40,Bfr62,Bfr227,Bfr67,Bfr275,Bfr257,Bfr220,Bfr17],[4,2218568412,140956908,5809160736,1207329632,99064780,559138596,479167380,1757394516,5445052160,332846632,3354839088,850900773,1064952800,177485468]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr5,Bfr13,Bfr9,Bfr221,Bfr40,Bfr62,Bfr227,Bfr67,Bfr275,Bfr276,Bfr277],[4,2218568412,140956908,5809160736,1207329632,1064952800,99064780,559138596,479167380,1757394516,5445052160,332846632,3354839088,850900773,177485468]⟩]
private theorem Bfrk8:FQ.allOk 14 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15],[3,16218720,40674044,41160162,16071741,1422596,4930079,7803600,740436,10965072,3624979,14766641,(-4930079),1196550,77865,1300599]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr16,Bfr17],[3,16218720,40674044,41160162,16071741,1422596,4930079,740436,10965072,3624979,14766641,(-4930079),1196550,77865,7803600,1300599]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr20,Bfr21,Bfr22,Bfr9,Bfr24,Bfr60,Bfr11,Bfr25,Bfr27,Bfr16,Bfr17],[12,64874880,4786200,311460,266423772,190221532,61647604,14029932,6824574,13341762,987248,44398332,118395828,(-24662717),31214400,5202396]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr20,Bfr21,Bfr22,Bfr7,Bfr9,Bfr24,Bfr60,Bfr11,Bfr25,Bfr61,Bfr17],[12,64874880,4786200,311460,266423772,190221532,61647604,14029932,31214400,6824574,13341762,987248,44398332,118395828,24662717,5202396]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr2,Bfr20,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr24,Bfr62,Bfr63,Bfr64,Bfr28,Bfr45],[4,21624960,1595400,34543204,15671784,15659168,20335812,10404800,987248,4144442,10475654,13593096,8636101,103820,1734132,54880216]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr2,Bfr3,Bfr22,Bfr7,Bfr8,Bfr10,Bfr24,Bfr40,Bfr63,Bfr64,Bfr28,Bfr65,Bfr66],[4,21624960,1595400,34543204,69923888,4676644,10404800,987248,6102532,14620096,11406744,8636101,103820,1734132,19720316,54264720]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr22,Bfr8,Bfr10,Bfr24,Bfr40,Bfr67,Bfr68,Bfr63,Bfr16,Bfr17],[4,21624960,1595400,103820,34543204,15659168,4676644,987248,20926620,14620096,26230832,19720316,34544404,8636101,10404800,1734132]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr22,Bfr7,Bfr8,Bfr10,Bfr24,Bfr40,Bfr67,Bfr68,Bfr69,Bfr70],[4,21624960,1595400,103820,34543204,15659168,4676644,10404800,987248,20926620,14620096,26230832,19720316,34544404,8636101,1734132]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr2,Bfr20,Bfr21,Bfr5,Bfr13,Bfr9,Bfr221,Bfr218,Bfr222,Bfr223,Bfr28,Bfr224,Bfr225],[2,1109284206,70478454,7548401986,49774526550,34205046364,603664816,532476400,49532390,838709772,9432218294,838709772,(-1932604187),88742734,559140474,838709772]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr39,Bfr7,Bfr10,Bfr227,Bfr11,Bfr223,Bfr28,Bfr228,Bfr229],[12,6655705236,422870724,3162668032,3070494036,3621988896,3194858400,10728638544,1677415788,4120630464,5584590684,7092573864,(-5575408219),532456404,99064780,12214610244]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr20,Bfr4,Bfr5,Bfr13,Bfr39,Bfr221,Bfr11,Bfr218,Bfr223,Bfr28,Bfr224,Bfr230],[2,1109284206,70478454,76307792,1407109908,619168913,603664816,532476400,247661950,771106941,67602831,2531092274,(-502846593),88742734,491537643,24766195]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr20,Bfr5,Bfr13,Bfr39,Bfr7,Bfr10,Bfr11,Bfr218,Bfr223,Bfr28,Bfr231],[2,1109284206,70478454,371478887,571631692,1159476034,603664816,532476400,742985850,279569298,1677419544,1677419544,549796674,(-502846593),88742734,24766195]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr20,Bfr45,Bfr5,Bfr13,Bfr7,Bfr221,Bfr132,Bfr11,Bfr218,Bfr223,Bfr28,Bfr232,Bfr233],[2,1109284206,70478454,1749874376,28076,603664816,532476400,213280273,66289025,76279716,734280889,1788134500,(-502846593),88742734,371478887,24766195]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr21,Bfr4,Bfr5,Bfr13,Bfr39,Bfr221,Bfr223,Bfr28,Bfr224,Bfr234,Bfr1,Bfr50,Bfr235],[2,1109284206,70478454,116881384,741244518,603664816,532476400,1981295600,838709772,(-502846593),88742734,559140474,24766195,440851126,3178075018,2598695105]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr5,Bfr13,Bfr39,Bfr221,Bfr227,Bfr223,Bfr28,Bfr224,Bfr228,Bfr234,Bfr50,Bfr243],[300,166392630900,10571768100,331006380895,90549722400,79871460000,326336611290,125806465800,59900012670,(-73222733320),13311410100,83871071100,440851126,3053652561,434343447630,88657173300]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr20,Bfr5,Bfr13,Bfr39,Bfr221,Bfr218,Bfr223,Bfr28,Bfr224,Bfr234,Bfr1,Bfr246],[150,83196315450,5285884050,13653482004,161257041470,45274861200,39935730000,1123040,62903232900,204189385810,(-19138988605),6655705050,41935535550,14038,125806185040,3714901174]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr3,Bfr20,Bfr5,Bfr13,Bfr39,Bfr7,Bfr10,Bfr11,Bfr223,Bfr28,Bfr228,Bfr234,Bfr247],[590,327238840770,20791143930,355584614990,579792479230,178081120720,157080538000,82970543510,82472942910,1056965852340,775902308910,(-129765239065),26179106530,3714901174,1733675764,427184093930]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr39,Bfr7,Bfr10,Bfr227,Bfr11,Bfr218,Bfr223,Bfr28,Bfr248],[2,1109284206,70478454,540307121,898127358,603664816,532476400,1733633650,279569298,686771744,821819566,1182095644,54472774,(-502846593),88742734,24766195]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr2,Bfr20,Bfr21,Bfr4,Bfr45,Bfr5,Bfr13,Bfr249,Bfr11,Bfr218,Bfr223,Bfr28,Bfr250],[6,3327852618,211435362,1605635509,10594974713,1603369825,1409196923,334976702,1810994448,1597429200,102002287,2283154901,7155082146,(-1435507333),266228202,46594883]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr2,Bfr20,Bfr21,Bfr4,Bfr5,Bfr249,Bfr251,Bfr11,Bfr218,Bfr222,Bfr223,Bfr220,Bfr17],[8,4437136824,281913816,362273363,14297075626,5088835690,162886988,2414659264,58344911,46594883,3634408386,7559624386,58344911,(-1603377224),2129905600,354970936]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr2,Bfr20,Bfr21,Bfr4,Bfr5,Bfr13,Bfr249,Bfr251,Bfr11,Bfr218,Bfr222,Bfr252,Bfr17],[8,4437136824,281913816,362273363,14297075626,5088835690,162886988,2414659264,2129905600,58344911,46594883,3634408386,7559624386,58344911,1603377224,354970936]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr9,Bfr221,Bfr257,Bfr28,Bfr50,Bfr224,Bfr265,Bfr232],[6,3327852618,211435362,8167578240,5578421496,2856115022,1045120574,1597429200,148597170,2516129316,2795695961,266228202,5704386910,1677421422,12154758412,6077379206]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr221,Bfr257,Bfr28,Bfr50,Bfr224,Bfr265,Bfr232,Bfr231],[4,2218568412,140956908,5197390210,1143263384,2069184648,861855016,1064952800,1677419544,1905074299,177485468,3142492740,1118280948,9919359908,4216694104,49532390]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr221,Bfr257,Bfr28,Bfr50,Bfr224,Bfr265,Bfr232,Bfr234],[6,3327852618,211435362,7796085315,971909226,3351438922,1540444474,1597429200,2516129316,3291019861,266228202,3723091310,1677421422,16117349612,5086731406,74298585]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr221,Bfr257,Bfr28,Bfr50,Bfr224,Bfr265,Bfr232,Bfr248],[12,6655705236,422870724,15592170630,457846752,7198201744,3576212848,3194858400,5032258632,6705870697,532456404,5464887020,3354842844,31739375324,10668786712,148597170]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr5,Bfr13,Bfr62,Bfr227,Bfr257,Bfr28,Bfr50,Bfr250,Bfr269,Bfr270,Bfr258,Bfr271],[4,2218568412,140956908,1351245636,1207329632,1064952800,8034127948,2224939136,507514901,177485468,4364973668,99064780,3221881772,495323900,1373543488,1224027444]⟩,⟨[Bfr278,Bfr95,Bfr3,Bfr21,Bfr256,Bfr5,Bfr134,Bfr14,Bfr9,Bfr221,Bfr40,Bfr279,Bfr220,Bfr74,Bfr280,Bfr281],[1,35239227,1118409866,200865921,485987284,314023409,12191001,266238200,24766195,139784649,559140474,554642103,1449924242,838707802,44371367,850900773]⟩,⟨[Bfr278,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr221,Bfr40,Bfr279,Bfr220,Bfr74,Bfr284,Bfr85,Bfr281],[3,105717681,1341351373,925293178,1428057511,522560287,798714600,74298585,419353947,1677421422,1663926309,5321747294,1174772033,121496821,133114101,3038689603]⟩,⟨[Bfr278,Bfr2,Bfr3,Bfr5,Bfr14,Bfr9,Bfr221,Bfr40,Bfr279,Bfr220,Bfr74,Bfr286,Bfr287,Bfr288,Bfr15,Bfr85],[8,3228563470,11964114848,3459779838,2129905600,198129560,1118277192,4473123792,4437136824,5739780318,4526219520,1045120574,7754798750,(-498178285),281913816,354970936]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr4,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr62,Bfr132,Bfr74,Bfr300,Bfr301,Bfr115],[1,554642103,1768444718,90894378,314023409,12191001,266238200,24766195,139784649,407283907,485987284,760006395,1598714197,806519407,35239227,44371367]⟩,⟨[Bfr278,Bfr8,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr74,Bfr300,Bfr146,Bfr97,Bfr153,Bfr57],[3,1663926309,105717681,2702619554,5641404203,1428057511,522560287,798714600,74298585,419353947,2852193455,2419558221,(-121496821),133114101,3038689603,2516129316]⟩,⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr74,Bfr300,Bfr335,Bfr15,Bfr85,Bfr171,Bfr50,Bfr57,Bfr338,Bfr346,Bfr351,Bfr339],[4,2218568412,1207329632,1064952800,3354831208,3226077628,12191001,140956908,177485468,3354839088,3235081596,2236561896,2090241148,559138596,99064780,9164020020]⟩]
private theorem Bfrk9:FQ.allOk 15 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr400,Bfr8,Bfr3,Bfr5,Bfr134,Bfr13,Bfr9,Bfr7,Bfr10,Bfr132,Bfr11,Bfr218,Bfr219,Bfr14,Bfr15,Bfr45],[2,675213732,908045977,138960680,7020,344838810,50681062,292223526,243317833,1099851731,243310813,1442540584,(-1217051242),75965106,86317658,57469802]⟩,⟨[Bfr400,Bfr8,Bfr3,Bfr5,Bfr134,Bfr9,Bfr7,Bfr10,Bfr132,Bfr11,Bfr218,Bfr219,Bfr14,Bfr15,Bfr220,Bfr85],[2,675213732,908045977,138960680,7020,50681062,292223526,243317833,1099851731,243310813,1442540584,(-1217051242),75965106,86317658,344838810,57469802]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr9,Bfr257,Bfr95,Bfr215,Bfr258,Bfr50,Bfr57,Bfr268],[12,4051282392,455790636,5770162336,12047386248,3718845248,2885123288,2069032860,304086372,(-383036279),517905948,344818812,10944056432,8689892092,4552250832,1753341156]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr3,Bfr256,Bfr5,Bfr13,Bfr9,Bfr7,Bfr257,Bfr95,Bfr215,Bfr258,Bfr50,Bfr57,Bfr259],[4,1350427464,151930212,4015795416,2885123288,277907320,689677620,101362124,584447052,112748181,172635316,114939604,5571406256,6743461748,2686311048,2885095208]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr275,Bfr257,Bfr95,Bfr215,Bfr258,Bfr50,Bfr57,Bfr263],[4,1350427464,151930212,6900890624,277907320,689677620,101362124,584447052,28080,(-608525621),172635316,114939604,5571406256,6743461748,2686311048,2885123288]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr20,Bfr5,Bfr134,Bfr13,Bfr9,Bfr7,Bfr227,Bfr257,Bfr95,Bfr215,Bfr57,Bfr264,Bfr417],[12,4051282392,455790636,46373133364,13306046920,12472324960,2069032860,304086372,1753341156,16714218768,2352977829,517905948,344818812,8058933144,20531258104,8230346912]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr257,Bfr95,Bfr215,Bfr50,Bfr57,Bfr264,Bfr418],[4,1350427464,151930212,5571406256,6900918704,277907320,689677620,101362124,584447052,784325943,172635316,114939604,6743461748,2686311048,2686311048,5571434336]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr9,Bfr62,Bfr257,Bfr95,Bfr215,Bfr258,Bfr50,Bfr269,Bfr268],[4,1350427464,151930212,2885095208,4015795416,277907320,689677620,101362124,2885123288,112748181,172635316,114939604,2686311048,6743461748,1367706344,584447052]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr257,Bfr95,Bfr215,Bfr55,Bfr272,Bfr57,Bfr273,Bfr1],[4,1350427464,151930212,6900918704,277907320,689677620,101362124,584447052,784325943,172635316,114939604,6743461748,2785717168,2686311048,5571406256,5472028216]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr67,Bfr257,Bfr95,Bfr215,Bfr55,Bfr57,Bfr273,Bfr274],[4,1350427464,151930212,4015795416,277907320,689677620,101362124,584447052,2885123288,784325943,172635316,114939604,(-1713095876),2686311048,5571406256,2686311048]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr226,Bfr3,Bfr5,Bfr134,Bfr9,Bfr221,Bfr62,Bfr227,Bfr275,Bfr257,Bfr220,Bfr85],[12,4051282392,455790636,517905948,1954658900,17380306628,2201428304,1367706344,304086372,1753341156,4552250832,14759559868,9426639488,2352977829,2069032860,344818812]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr9,Bfr221,Bfr62,Bfr227,Bfr275,Bfr276,Bfr280],[12,4051282392,455790636,517905948,1954658900,17380306628,2201428304,1367706344,2069032860,304086372,1753341156,4552250832,14759559868,9426639488,2352977829,344818812]⟩]
private theorem Bfrk10:FQ.allOk 15 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr20,Bfr21,Bfr22,Bfr7,Bfr8,Bfr23,Bfr24,Bfr25,Bfr26,Bfr27,Bfr28,Bfr29],[4,21624960,1595400,103820,244257742,1011714322,692501114,4676644,10404800,987248,5304212,14620096,192442336,17272202,(-39474483),1734132,17272202]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr21,Bfr4,Bfr22,Bfr7,Bfr30,Bfr11,Bfr25,Bfr26,Bfr31,Bfr27,Bfr28,Bfr32],[36,194624640,14358600,934380,617284026,54503644,115749210,42089796,93643200,1575184,118899578,149370188,38125424,409366896,(-120621559),15607188,7310048]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr21,Bfr4,Bfr22,Bfr7,Bfr33,Bfr11,Bfr34,Bfr35,Bfr36,Bfr28,Bfr37,Bfr38],[108,583873920,43075800,2803140,1769460998,201315348,242803974,126269388,280929600,133278480,156781014,562486836,1380281376,(-368165413),46821564,1575184,21930144]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr22,Bfr7,Bfr39,Bfr9,Bfr10,Bfr40,Bfr11,Bfr36,Bfr28,Bfr37,Bfr41],[6,32437440,2393100,155730,91290812,7185246,7014966,15607200,51793554,21930144,46690590,24491424,37007886,(-27130837),2601198,493624,59197914]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr20,Bfr4,Bfr22,Bfr7,Bfr39,Bfr24,Bfr34,Bfr36,Bfr28,Bfr42,Bfr43],[4,21624960,1595400,103820,86349080,14662644,23131568,14799444,4676644,10404800,4936240,17272202,49337756,(-9866319),1734132,2652106,493624]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr4,Bfr22,Bfr7,Bfr39,Bfr9,Bfr10,Bfr11,Bfr34,Bfr36,Bfr28,Bfr44],[4,21624960,1595400,103820,69847056,24535124,11556508,4676644,10404800,14808720,14620096,11431388,22987896,9847836,(-9866319),1734132,493624]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr20,Bfr45,Bfr22,Bfr7,Bfr24,Bfr34,Bfr46,Bfr36,Bfr28,Bfr42,Bfr47,Bfr48],[4,21624960,1595400,103820,81476602,23259092,12299443,4676644,10404800,17272202,44465278,2363201,(-9866319),1734132,2652106,73038,493624]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr4,Bfr22,Bfr7,Bfr39,Bfr24,Bfr36,Bfr28,Bfr42,Bfr49,Bfr50,Bfr51],[2,10812480,797700,51910,18505662,4850880,12335962,2338322,5202400,19744960,8636101,(-6170300),867066,1326053,246812,32835732,4948562]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr4,Bfr22,Bfr7,Bfr24,Bfr27,Bfr28,Bfr52,Bfr42,Bfr53,Bfr50,Bfr54],[54,291936960,21537900,1401570,489780394,545617920,333070974,63134694,140464800,233174727,1234060,23410782,3948992,35803431,740436,886564764,458737626]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr22,Bfr7,Bfr9,Bfr27,Bfr28,Bfr52,Bfr53,Bfr55,Bfr56,Bfr57,Bfr58],[300,1621872000,119655000,7786500,2763477895,3540919140,350748300,780360000,1096507200,(-715231115),130059900,4948562,29598957,4925359800,2293688130,2590830300,6437770560]⟩,⟨[Bfr0,Bfr1,Bfr18,Bfr19,Bfr2,Bfr3,Bfr22,Bfr7,Bfr39,Bfr9,Bfr10,Bfr40,Bfr11,Bfr36,Bfr28,Bfr37,Bfr59],[240,1297497600,95724000,6229200,3700964075,879388980,280598640,624288000,2071742160,877205760,1867623600,979656960,1480315440,(-591917530),104047920,12322,29598957]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr3,Bfr21,Bfr22,Bfr13,Bfr8,Bfr9,Bfr24,Bfr62,Bfr73,Bfr16,Bfr74,Bfr75,Bfr76],[1,398850,25955,20332658,7782015,1169161,2601200,246812,1802013,1853011,4930079,5406240,14502229,8635851,433533,8636101]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr24,Bfr40,Bfr73,Bfr16,Bfr74,Bfr84,Bfr85,Bfr76],[12,4786200,311460,1409720,143507612,5690384,19720316,31214400,2961744,43860288,15912636,64874880,213467380,102220492,4930079,5202396,123353528]⟩,⟨[Bfr71,Bfr72,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr24,Bfr40,Bfr73,Bfr16,Bfr74,Bfr87,Bfr88,Bfr14,Bfr85],[12,311460,1409720,266861140,5690384,19720316,31214400,2961744,43860288,15912636,64874880,90113852,102220492,123353528,(-4930079),4786200,5202396]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr10,Bfr110,Bfr99,Bfr111,Bfr112,Bfr113,Bfr114,Bfr115],[3,16218720,25907553,25088421,1422596,4930079,7803600,740436,10965072,6235179,16071741,(-4930079),14766641,24528639,1196550,77865,1300599]⟩,⟨[Bfr71,Bfr1,Bfr64,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr74,Bfr112,Bfr152,Bfr15,Bfr97,Bfr153,Bfr57],[12,64874880,4786200,108850612,282773776,5690384,19720316,31214400,2961744,43860288,118133128,98114556,(-4930079),311460,5202396,123353528,103633212]⟩,⟨[Bfr217,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr9,Bfr221,Bfr260,Bfr257,Bfr28,Bfr50,Bfr224,Bfr229,Bfr261,Bfr262],[4,2218568412,140956908,5445052160,5809188812,1207329632,1064952800,99064780,1677419544,2090241148,(-1032929573),177485468,6589912804,1118280948,2090241148,2090241148,7535321384]⟩,⟨[Bfr278,Bfr95,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr79,Bfr279,Bfr220,Bfr282,Bfr280,Bfr283],[10,352392270,8387078020,3219989954,1391559998,3281679966,6785984772,3767660692,2662382000,247661950,1397846490,2795699240,5546421030,9635985372,607907131,443713670,6077379206]⟩,⟨[Bfr278,Bfr95,Bfr2,Bfr3,Bfr20,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr79,Bfr279,Bfr220,Bfr285,Bfr85,Bfr283],[10,352392270,8387078020,3219989954,4673239964,6785984772,3767660692,2662382000,247661950,1397846490,9845039898,6077379206,5546421030,9635985372,607907131,443713670,6077379206]⟩,⟨[Bfr278,Bfr95,Bfr3,Bfr5,Bfr14,Bfr289,Bfr221,Bfr40,Bfr79,Bfr279,Bfr220,Bfr74,Bfr287,Bfr91,Bfr290,Bfr291,Bfr85],[2,70478454,3644830550,603664816,532476400,49532390,279569298,969683778,49532390,1109284206,426743136,2275740234,930497744,548792240,1639509254,354249423,88742734]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr23,Bfr221,Bfr40,Bfr220,Bfr74,Bfr294,Bfr15,Bfr295,Bfr97,Bfr296],[6,3327852618,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,7315641970,5032246812,(-971974568),211435362,3038689603,266228202,3038689603]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr23,Bfr221,Bfr40,Bfr220,Bfr74,Bfr294,Bfr298,Bfr297,Bfr104,Bfr296],[6,3327852618,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,7315641970,5032246812,(-971974568),3038689603,211435362,266228202,3038689603]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr23,Bfr221,Bfr40,Bfr220,Bfr74,Bfr294,Bfr299,Bfr297,Bfr108,Bfr296],[6,3327852618,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,7315641970,5032246812,(-971974568),3038689603,211435362,266228202,3038689603]⟩,⟨[Bfr278,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr23,Bfr221,Bfr40,Bfr279,Bfr74,Bfr294,Bfr305,Bfr304,Bfr306,Bfr296,Bfr307],[6,4533289102,2856115022,1045120574,1597429200,148597170,2682702746,838707894,672140098,3327852618,5032246812,(-971974568),211435362,1464303240,266228202,3038689603,2294797837]⟩,⟨[Bfr278,Bfr3,Bfr4,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr62,Bfr132,Bfr74,Bfr304,Bfr306,Bfr308,Bfr309,Bfr310],[1,1768444718,90894378,314023409,12191001,266238200,24766195,139784649,407283907,485987284,760006395,1598714197,244050540,44371367,35239227,88742734,(-554642103)]⟩,⟨[Bfr278,Bfr3,Bfr4,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr62,Bfr132,Bfr74,Bfr306,Bfr308,Bfr309,Bfr311,Bfr312],[1,1768444718,90894378,314023409,12191001,266238200,24766195,139784649,407283907,485987284,760006395,1598714197,44371367,35239227,88742734,(-59169839),184880701]⟩,⟨[Bfr278,Bfr3,Bfr256,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr132,Bfr279,Bfr74,Bfr294,Bfr306,Bfr296,Bfr308,Bfr313],[2,3181918500,868065260,662683254,59018438,532476400,49532390,131593049,147976249,1381467046,621183126,3058882650,(-34636436),88742734,177485468,70478454,488101080]⟩,⟨[Bfr278,Bfr8,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr79,Bfr220,Bfr74,Bfr136,Bfr320,Bfr288,Bfr15,Bfr85],[2,1109284206,5050945730,1043238259,2131001486,1527336670,532476400,49532390,279569298,559139848,1591717400,1677415604,1934511329,(-1602378107),508483692,70478454,88742734]⟩,⟨[Bfr278,Bfr8,Bfr95,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr79,Bfr220,Bfr320,Bfr321,Bfr104],[10,5546421030,352392270,8387078020,3219989954,1391559998,3281679966,6785984772,3767660692,2662382000,247661950,1397846490,2795699240,4089564342,(-6077379206),607907131,443713670]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr79,Bfr220,Bfr320,Bfr322,Bfr15,Bfr145],[10,5546421030,8387078020,3219989954,1391559998,3281679966,6785984772,3767660692,2662382000,247661950,1397846490,2795699240,4089564342,(-6077379206),607907131,352392270,443713670]⟩,⟨[Bfr278,Bfr8,Bfr95,Bfr3,Bfr5,Bfr14,Bfr9,Bfr10,Bfr221,Bfr79,Bfr220,Bfr324,Bfr320,Bfr146,Bfr97,Bfr150,Bfr151],[6,3327852618,211435362,33629266,6151071424,1597429200,148597170,259302918,838707894,1204715254,1910391042,2170038488,(-3374753742),319465315,266228202,7202285300,7655074936]⟩,⟨[Bfr278,Bfr8,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr23,Bfr40,Bfr220,Bfr320,Bfr146,Bfr97,Bfr325,Bfr326],[10,5546421030,352392270,8387078020,3219989954,6785984772,3767660692,2662382000,247661950,6982958478,1404139242,4089564342,(-6077379206),607907131,443713670,1397846490,6077379206]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr334,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr170,Bfr171,Bfr50,Bfr57,Bfr337,Bfr178],[6,3327852618,1810994448,1597429200,3769402024,12051191922,13863892190,(-2251525629),211435362,266228202,148597170,9544634686,13090921618,9884869206,7218369264,1836041166,2594422854]⟩,⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr74,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr171,Bfr50,Bfr57,Bfr338,Bfr337,Bfr339],[2,1109284206,603664816,532476400,1925077554,247661950,2108362714,191841963,70478454,88742734,49532390,1182095644,1369878848,2406123088,3769402024,612013722,4829671960]⟩,⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr289,Bfr74,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr171,Bfr50,Bfr57,Bfr338,Bfr346,Bfr339],[2,1109284206,603664816,532476400,49532390,1726947994,49532390,1712103594,43244793,70478454,88742734,1578354764,1568008408,1118280948,1589976864,279569298,3096038310]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr77,Bfr5,Bfr14,Bfr289,Bfr300,Bfr335,Bfr15,Bfr85,Bfr170,Bfr171,Bfr50,Bfr57,Bfr346,Bfr203],[4,2218568412,2738180632,99064780,1207329632,1064952800,99064780,3226077628,111255781,140956908,177485468,3453895988,6412475956,6589912804,2236561896,559138596,3279018508]⟩,⟨[Bfr278,Bfr8,Bfr20,Bfr5,Bfr14,Bfr289,Bfr74,Bfr320,Bfr360,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr57,Bfr361,Bfr151],[72,39934231416,33139738376,21731933376,19169150400,1224027444,151758168848,4019720424,43675743340,240811811512,(-51360450839),2537224344,3194738424,559138596,54795717624,136537451372,96023406076]⟩,⟨[Bfr278,Bfr8,Bfr21,Bfr5,Bfr14,Bfr289,Bfr74,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr181,Bfr57,Bfr362,Bfr203],[744,412653724632,81008543644,224563311552,198081220800,74394609696,1144715237900,103283437156,806617313120,79730104053,26217984888,33012297048,5777765492,417433196056,566222415448,61746326108,1524902662244]⟩,⟨[Bfr278,Bfr8,Bfr20,Bfr5,Bfr14,Bfr74,Bfr320,Bfr360,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr181,Bfr57,Bfr363,Bfr361],[48,26622820944,222117065548,14487955584,12779433600,301196019196,1863795320,74181256988,339165550128,(-91182432733),1691482896,2129825616,372759064,110711735404,36530478416,816018296,325321642644]⟩,⟨[Bfr278,Bfr8,Bfr20,Bfr5,Bfr14,Bfr23,Bfr74,Bfr320,Bfr360,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr368,Bfr361,Bfr151],[6,3327852618,5549707376,1810994448,1597429200,7218369264,15434576582,742985850,4829671960,25643775982,(-5461564061),211435362,266228202,148597170,1836041166,12840153728,8375958892]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr23,Bfr40,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr368,Bfr369,Bfr203],[20,11092842060,25161253760,29045944060,6036648160,5324764000,21846153604,32949564020,8387097720,32904583580,6351278295,704784540,887427340,1677419544,27397858812,1182095644,102709280660]⟩,⟨[Bfr278,Bfr8,Bfr20,Bfr5,Bfr14,Bfr23,Bfr74,Bfr320,Bfr360,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr181,Bfr370,Bfr361],[48,26622820944,222117065548,14487955584,12779433600,36530478416,301196019196,1863795320,74181256988,339165550128,(-91182432733),1691482896,2129825616,372759064,110711735404,816018296,325321642644]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr40,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr269,Bfr326,Bfr368,Bfr203],[4,2218568412,3850155108,5809188812,1207329632,1064952800,6589912804,(-686771744),1852534140,679207837,140956908,177485468,99064780,1777666628,1182095644,1224027444,8720899692]⟩,⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr289,Bfr40,Bfr74,Bfr320,Bfr360,Bfr300,Bfr335,Bfr15,Bfr85,Bfr269,Bfr374,Bfr151,Bfr375],[10,5546421030,3018324080,2662382000,247661950,15370349270,1104432740,247661950,1589976864,14920425426,(-1771247115),352392270,443713670,9778944530,1397846490,9481750684,10710260958]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr5,Bfr14,Bfr289,Bfr40,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr269,Bfr203,Bfr151,Bfr150],[6,3327852618,5551712321,1810994448,1597429200,102002287,9884869206,334976702,5509069846,269519028,211435362,266228202,46594883,5318559404,6820105444,9729528742,5367223514]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr289,Bfr40,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr269,Bfr374,Bfr203,Bfr153],[2,1109284206,3305302758,1369090316,603664816,532476400,49532390,3294956402,49532390,1712103594,43244793,70478454,88742734,2176675454,279569298,1589976864,1578354764]⟩,⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr221,Bfr79,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr383,Bfr384,Bfr170,Bfr171,Bfr50],[2,1109284206,603664816,532476400,724248084,76307792,1103561266,3820161346,(-502846593),70478454,88742734,444678786,932207108,24766195,3541829820,5503516988,2286441502]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr221,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr384,Bfr181,Bfr50,Bfr385],[2,1109284206,6435724096,1864414216,603664816,532476400,838709772,2035768374,5684575562,(-502846593),70478454,88742734,559140474,24766195,4758308492,3294956402,1788106424]⟩,⟨[Bfr278,Bfr8,Bfr5,Bfr14,Bfr221,Bfr74,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr386,Bfr181,Bfr50,Bfr387,Bfr388],[62,34387810386,18713609296,16506768400,26000002932,41405594048,94442238322,238888679878,(-39207871703),2184832074,2751024754,17333354694,63145090552,52550800876,60738054414,3129714777,4723925464]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr5,Bfr14,Bfr221,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr386,Bfr181,Bfr50,Bfr390,Bfr391],[2,1109284206,3770755048,603664816,532476400,838709772,1141715162,3896469138,(-502846593),70478454,88742734,559140474,1847223628,2076148856,4248126818,457846516,24766195]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr5,Bfr14,Bfr7,Bfr74,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr384,Bfr181,Bfr55,Bfr56,Bfr57],[2,1109284206,8300138312,603664816,532476400,279569298,6435724096,2035768374,5684575562,(-502846593),70478454,88742734,24766195,4758308492,(-3140767694),1788106424,1677419544]⟩,⟨[Bfr278,Bfr8,Bfr3,Bfr77,Bfr5,Bfr14,Bfr221,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr390,Bfr392,Bfr50,Bfr203],[8,4437136824,14167319280,686775684,2414659264,2129905600,3354839088,(-3050959092),350237072,1625829577,281913816,354970936,2236561896,1373535608,99064780,16534656816,14548863796]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr20,Bfr5,Bfr14,Bfr221,Bfr74,Bfr334,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr393,Bfr394],[2,1109284206,2616158856,974222694,603664816,532476400,838709772,4269179096,2044531104,5199159618,3833233634,(-750508543),70478454,88742734,559140474,1182095644,49532390]⟩,⟨[Bfr278,Bfr8,Bfr95,Bfr2,Bfr20,Bfr5,Bfr14,Bfr289,Bfr221,Bfr79,Bfr74,Bfr334,Bfr320,Bfr395,Bfr300,Bfr396,Bfr85],[6,3327852618,211435362,4529806438,3008361918,1810994448,1597429200,148597170,838707894,1118280948,1780940592,1129903048,2420025366,2498502396,5159554982,1062748269,266228202]⟩,⟨[Bfr278,Bfr8,Bfr95,Bfr2,Bfr20,Bfr5,Bfr14,Bfr289,Bfr221,Bfr79,Bfr74,Bfr334,Bfr320,Bfr395,Bfr300,Bfr85,Bfr397],[6,3327852618,211435362,4529806438,3008361918,1810994448,1597429200,148597170,838707894,1118280948,1780940592,1129903048,2420025366,2498502396,5159554982,266228202,1062748269]⟩,⟨[Bfr278,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr79,Bfr74,Bfr334,Bfr320,Bfr398,Bfr310,Bfr215],[6,211435362,5161399414,2775492780,3342102306,1531107858,1597429200,148597170,838707894,4812791103,3281683245,478754529,607907131,(-1457961852),(-3836288404),(-3327852618),266228202]⟩,⟨[Bfr278,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr79,Bfr74,Bfr334,Bfr320,Bfr311,Bfr312,Bfr215],[6,211435362,5161399414,2775492780,3342102306,1531107858,1597429200,148597170,838707894,4812791103,3281683245,478754529,607907131,(-1457961852),(-2727004198),1109284206,266228202]⟩,⟨[Bfr278,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr79,Bfr74,Bfr334,Bfr320,Bfr399,Bfr313,Bfr215],[6,211435362,5161399414,2775492780,3342102306,1531107858,1597429200,148597170,838707894,4812791103,3281683245,478754529,607907131,(-1457961852),508435786,3327852618,266228202]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr2,Bfr20,Bfr5,Bfr13,Bfr9,Bfr23,Bfr221,Bfr227,Bfr401,Bfr402,Bfr223,Bfr215,Bfr403],[4,1350427464,151930212,172635316,49511641384,46996430368,277907320,689677620,101362124,1517416944,584447052,53739892116,1343155524,16316678528,(-3294843689),114939604,1343155524]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr20,Bfr4,Bfr5,Bfr13,Bfr289,Bfr79,Bfr227,Bfr11,Bfr218,Bfr402,Bfr223,Bfr215,Bfr336],[12,4051282392,455790636,517905948,9820073490,2782211432,833721960,2069032860,206678530,693717740,2684261062,2501850752,10834389214,6145593530,(-3213033403),344818812,97407842]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr20,Bfr4,Bfr5,Bfr13,Bfr79,Bfr227,Bfr11,Bfr218,Bfr402,Bfr223,Bfr215,Bfr404,Bfr336],[36,12153847176,1367371908,1553717844,26153363990,2146278396,2501165880,6207098580,4561295580,13013067906,3785338716,30849739402,25050493550,(-10465814329),1034456436,206678530,292223526]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr226,Bfr3,Bfr5,Bfr13,Bfr405,Bfr7,Bfr10,Bfr227,Bfr11,Bfr223,Bfr215,Bfr404,Bfr406],[12,4051282392,455790636,517905948,995092328,8253659532,833721960,2069032860,13216665444,1753341156,1977205704,10194246396,5018069424,(-6523493489),344818812,101362124,14737097304]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr2,Bfr3,Bfr20,Bfr4,Bfr5,Bfr13,Bfr405,Bfr221,Bfr218,Bfr223,Bfr215,Bfr224,Bfr407],[4,1350427464,151930212,172635316,607986062,366758952,4094891028,659068568,277907320,689677620,506810620,1343155524,5925987008,(-1115343261),114939604,758708472,50681062]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr226,Bfr3,Bfr5,Bfr13,Bfr405,Bfr7,Bfr10,Bfr132,Bfr11,Bfr218,Bfr223,Bfr215,Bfr408],[4,1350427464,151930212,172635316,760187850,194297970,277907320,689677620,1520431860,584447052,1500228826,1186082222,1500228826,1871502048,(-1115343261),114939604,50681062]⟩]
private theorem Bfrk12:FQ.allOk 16 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr20,Bfr77,Bfr5,Bfr13,Bfr409,Bfr221,Bfr132,Bfr218,Bfr223,Bfr215,Bfr224,Bfr410,Bfr411],[4,1350427464,151930212,172635316,2067760868,56160,277907320,689677620,545686846,1159804128,366702792,4405611308,(-1115343261),114939604,575357076,760187850,50681062]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr5,Bfr13,Bfr405,Bfr221,Bfr227,Bfr223,Bfr215,Bfr224,Bfr412,Bfr1,Bfr413,Bfr50,Bfr414],[116,39162396456,4405976148,5006424164,8059312280,20000650980,209940568432,38951510196,145426435104,(-49936139229),3333248516,22002545688,3228869264,110063580488,3518236932,50133955588,48368972688]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr226,Bfr5,Bfr13,Bfr405,Bfr221,Bfr227,Bfr223,Bfr215,Bfr404,Bfr224,Bfr412,Bfr50,Bfr415],[300,101282059800,11394765900,12947648700,398332436870,20843049000,51725821500,356299760640,100736664300,712309620,(-83261393495),8620470300,77870216,56903135400,3684274326,505047321480,62725867800]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr3,Bfr20,Bfr5,Bfr13,Bfr405,Bfr221,Bfr218,Bfr223,Bfr215,Bfr224,Bfr412,Bfr1,Bfr246],[20,6752137320,759651060,863176580,6647343216,21996735100,1389536600,3448388100,149760,6715777620,27857021920,(-3042681925),574698020,3793542360,1872,13431517800,506806876]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr3,Bfr20,Bfr5,Bfr13,Bfr405,Bfr7,Bfr10,Bfr11,Bfr223,Bfr215,Bfr404,Bfr412,Bfr247],[236,79675220376,8963882508,10185483644,201996085200,237261971636,16396531880,40690979580,33957827860,34482376068,476633862936,317563107384,(-58203149259),6781436636,1520420628,709551716,218874408712]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr226,Bfr3,Bfr5,Bfr13,Bfr405,Bfr7,Bfr10,Bfr227,Bfr11,Bfr218,Bfr223,Bfr215,Bfr416],[4,1350427464,151930212,172635316,1105109814,2049079468,277907320,689677620,3547674340,584447052,659068568,1682320516,1672689808,857880808,(-1115343261),114939604,50681062]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr20,Bfr5,Bfr289,Bfr221,Bfr251,Bfr227,Bfr11,Bfr218,Bfr401,Bfr402,Bfr223,Bfr220,Bfr85],[84,28358976744,3190534452,3625341636,46433296040,5836053720,834945858,1924118124,431219582,44283178288,28869465372,43011941858,834945858,51798280690,(-18761272997),14483230020,2413731684]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr72,Bfr20,Bfr5,Bfr13,Bfr289,Bfr23,Bfr251,Bfr227,Bfr11,Bfr218,Bfr401,Bfr402,Bfr252,Bfr85],[8,2700854928,303860424,345270632,3811387520,555814640,1379355240,56612485,1282745416,48703921,4874089038,2337161866,3874949123,56612485,5383657563,1817329462,229879208]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr9,Bfr7,Bfr257,Bfr95,Bfr215,Bfr50,Bfr57,Bfr419,Bfr410],[12,4051282392,455790636,16714218768,12047386248,3718845248,2885123288,2069032860,304086372,1753341156,5088991937,517905948,344818812,8689892092,8058933144,21888112864,10944056432]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr7,Bfr257,Bfr95,Bfr215,Bfr50,Bfr57,Bfr419,Bfr410,Bfr408],[2,675213732,75965106,2659000473,690190096,704275978,565322318,344838810,292223526,869282432,86317658,57469802,1110441602,1343155524,4577171614,1908477842,25340531]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr7,Bfr257,Bfr95,Bfr215,Bfr50,Bfr57,Bfr419,Bfr410,Bfr412],[12,4051282392,455790636,15954002838,2620708716,4732466488,3898744528,2069032860,1753341156,6102613177,517905948,344818812,4635407132,8058933144,29997082784,8916813952,152043186]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr134,Bfr13,Bfr7,Bfr257,Bfr95,Bfr215,Bfr50,Bfr57,Bfr419,Bfr410,Bfr416],[6,2025641196,227895318,7977001419,550138428,2619638554,2202777574,1034516430,876670578,3114657916,258952974,172409406,1304082326,4029466572,14745136082,4711812286,76021593]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr5,Bfr13,Bfr62,Bfr227,Bfr257,Bfr95,Bfr215,Bfr258,Bfr50,Bfr269,Bfr326,Bfr336,Bfr271],[4,1350427464,151930212,2339595044,277907320,689677620,8966850728,2065932024,619558801,172635316,114939604,659068568,4677529724,4814018560,506810620,101362124,1240071180]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr40,Bfr62,Bfr279,Bfr220,Bfr74,Bfr421,Bfr281],[1,37982553,43158829,429468014,182225011,112748181,172419405,25340531,146111763,736486127,1025027610,383036279,337606866,1193836539,209845103,28734901,784325943]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr40,Bfr279,Bfr220,Bfr74,Bfr284,Bfr424,Bfr281],[12,455790636,517905948,3621471052,3718845248,2885123288,2069032860,304086372,809750012,943591144,6171750856,4051282392,17390328700,2518141236,383036279,344818812,10944056432]⟩,⟨[Bfr420,Bfr97,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr40,Bfr279,Bfr220,Bfr74,Bfr288,Bfr15,Bfr424,Bfr281],[12,517905948,3621471052,3718845248,2885123288,2069032860,304086372,809750012,943591144,6171750856,4051282392,17390328700,2518141236,(-383036279),455790636,344818812,10944056432]⟩,⟨[Bfr420,Bfr8,Bfr2,Bfr3,Bfr302,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr110,Bfr294,Bfr111,Bfr300,Bfr301,Bfr145,Bfr433],[30,10128205980,6295353090,20044799190,1284821907,6727469306,4643164406,5172582150,760215930,4383352890,10073666430,(-3830362790),16001652743,21372666390,1139476590,1294764870,862047030]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr5,Bfr14,Bfr74,Bfr300,Bfr335,Bfr15,Bfr424,Bfr50,Bfr171,Bfr57,Bfr338,Bfr346,Bfr351,Bfr339],[4,1350427464,172635316,277907320,689677620,839380412,2849688852,112748181,151930212,114939604,5904081336,2686311048,1517416944,2885123288,584447052,101362124,7740299116]⟩]
private theorem Bfrk13:FQ.allOk 16 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr71,Bfr64,Bfr72,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr73,Bfr16,Bfr74,Bfr80,Bfr81,Bfr82],[60,23931000,1557300,447420592,523873124,343539524,151805448,221955108,156072000,14808720,219301440,26521060,324374400,573922788,70730468,37026369,26011980,370060584]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr73,Bfr16,Bfr74,Bfr86,Bfr85,Bfr82],[60,23931000,1557300,447420592,523873124,343539524,151805448,221955108,156072000,14808720,219301440,26521060,324374400,573922788,70730468,37026369,26011980,370060584]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr3,Bfr21,Bfr22,Bfr13,Bfr89,Bfr24,Bfr40,Bfr90,Bfr73,Bfr74,Bfr87,Bfr91,Bfr92,Bfr93,Bfr85],[4,1595400,103820,101660948,7295576,4676644,10404800,987248,14620096,2342468,987248,21624960,55046172,11079892,19515520,31567292,6904575,1734132]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr24,Bfr40,Bfr16,Bfr74,Bfr99,Bfr14,Bfr95,Bfr100,Bfr97,Bfr101],[3,16218720,352430,35876903,1422596,4930079,7803600,740436,10965072,3978159,37148125,25555123,(-4930079),1196550,77865,15419191,1300599,15419191]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr24,Bfr40,Bfr16,Bfr74,Bfr99,Bfr105,Bfr103,Bfr15,Bfr104,Bfr101],[3,16218720,352430,35876903,1422596,4930079,7803600,740436,10965072,3978159,37148125,25555123,(-4930079),15419191,1196550,77865,1300599,15419191]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr24,Bfr40,Bfr16,Bfr74,Bfr99,Bfr109,Bfr103,Bfr107,Bfr108,Bfr101],[3,16218720,352430,35876903,1422596,4930079,7803600,740436,10965072,3978159,37148125,25555123,(-4930079),15419191,1196550,77865,1300599,15419191]⟩,⟨[Bfr71,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr23,Bfr24,Bfr40,Bfr73,Bfr74,Bfr99,Bfr121,Bfr122,Bfr119,Bfr123,Bfr101,Bfr124],[3,36229333,1422596,4930079,7803600,740436,352430,10965072,3625729,16218720,25907553,(-4930079),1196550,77865,7192533,1300599,15419191,11543578]⟩,⟨[Bfr71,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr10,Bfr110,Bfr99,Bfr111,Bfr122,Bfr119,Bfr123,Bfr127,Bfr128,Bfr129],[3,25907553,25088421,1422596,4930079,7803600,740436,10965072,6235179,16071741,(-4930079),14766641,77865,7192533,1300599,1196550,2679063,(-16218720)]⟩,⟨[Bfr71,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr10,Bfr110,Bfr99,Bfr111,Bfr122,Bfr123,Bfr127,Bfr128,Bfr130,Bfr131],[3,25907553,25088421,1422596,4930079,7803600,740436,10965072,6235179,16071741,(-4930079),14766641,77865,1300599,1196550,2679063,(-1786293),5406240]⟩,⟨[Bfr71,Bfr3,Bfr4,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr110,Bfr132,Bfr73,Bfr74,Bfr99,Bfr122,Bfr123,Bfr101,Bfr127,Bfr133],[3,50568302,10713240,1422596,4930079,7803600,740436,10965072,11141287,3625729,9026187,29533282,(-4930079),77865,1300599,2679063,1196550,7192533]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr20,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr9,Bfr79,Bfr16,Bfr74,Bfr140,Bfr141,Bfr142,Bfr14,Bfr85],[12,64874880,311460,377735968,71844170,95114004,109143936,31214400,2961744,43860288,34544404,114662592,103630212,161882286,(-106388574),39781731,4786200,5202396]⟩,⟨[Bfr71,Bfr1,Bfr64,Bfr72,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr9,Bfr79,Bfr16,Bfr141,Bfr143,Bfr104],[60,324374400,23931000,1557300,518151060,453142656,75470492,197338564,151805448,221955108,156072000,14808720,219301440,172722020,249548388,(-370060584),37026369,26011980]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr16,Bfr74,Bfr141,Bfr144,Bfr14,Bfr95,Bfr145],[60,324374400,447420592,523873124,343539524,151805448,221955108,156072000,14808720,219301440,26521060,249548388,70730468,(-370060584),37026369,23931000,1557300,26011980]⟩,⟨[Bfr71,Bfr1,Bfr64,Bfr3,Bfr77,Bfr5,Bfr13,Bfr8,Bfr24,Bfr79,Bfr16,Bfr148,Bfr141,Bfr149,Bfr15,Bfr97,Bfr150,Bfr151],[24,129749760,9572400,64182832,62779860,163650316,62428800,5923488,87720576,10608424,142257636,95855090,(-169243374),18347071,622920,10404792,303115514,267750280]⟩,⟨[Bfr71,Bfr1,Bfr64,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr23,Bfr40,Bfr16,Bfr154,Bfr152,Bfr15,Bfr97,Bfr155,Bfr156],[20,108124800,7977000,172717020,151047552,50601816,73985036,52024000,4936240,140304844,32417176,83182796,(-123353528),12342123,519100,8670660,73100480,123353528]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr2,Bfr3,Bfr22,Bfr13,Bfr89,Bfr90,Bfr74,Bfr157,Bfr154,Bfr158,Bfr112,Bfr159,Bfr14,Bfr85,Bfr160],[108,583873920,2803140,1025122892,335004348,126269388,280929600,4725552,237799156,621938164,600012876,1676615744,228348052,1836210988,(-361864677),43075800,46821564,21930144]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr77,Bfr22,Bfr13,Bfr24,Bfr79,Bfr141,Bfr112,Bfr167,Bfr14,Bfr85,Bfr168,Bfr169,Bfr170,Bfr171,Bfr50],[12,64874880,311460,38683720,14029932,31214400,43860288,5304212,44608308,187331172,(-29598957),4786200,5202396,73787520,1480872,251205252,311032680,117922660]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr2,Bfr3,Bfr22,Bfr13,Bfr24,Bfr154,Bfr112,Bfr159,Bfr14,Bfr85,Bfr42,Bfr180,Bfr181,Bfr50,Bfr182],[4,21624960,103820,128273400,49191680,4676644,10404800,17272202,39465276,111635404,(-9866319),1595400,1734132,2652106,493624,93729996,65671464,34529036]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr22,Bfr13,Bfr24,Bfr74,Bfr154,Bfr112,Bfr159,Bfr14,Bfr85,Bfr42,Bfr185,Bfr181,Bfr50,Bfr186,Bfr187],[124,670373760,3218420,144975964,322548800,535438262,751605088,2043311098,5100472608,(-847890929),49457400,53758092,82215286,1348252618,1029012182,1284210296,69505848,108407008]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr2,Bfr3,Bfr22,Bfr13,Bfr24,Bfr154,Bfr112,Bfr159,Bfr14,Bfr85,Bfr42,Bfr185,Bfr50,Bfr188,Bfr189],[12,64874880,311460,29645176,209771664,14029932,31214400,51816606,(-14824088),68466380,(-14790237),4786200,5202396,7956318,73985036,197014392,88809124,2961744]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr3,Bfr22,Bfr13,Bfr24,Bfr154,Bfr112,Bfr159,Bfr14,Bfr85,Bfr42,Bfr185,Bfr181,Bfr50,Bfr190,Bfr191],[12,64874880,311460,266005696,14029932,31214400,51816606,66602274,231319104,(-29598957),4786200,5202396,7956318,111008882,125809326,256229720,29597888,1480872]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr3,Bfr22,Bfr13,Bfr9,Bfr74,Bfr154,Bfr112,Bfr159,Bfr14,Bfr85,Bfr180,Bfr181,Bfr55,Bfr192,Bfr57],[4,21624960,103820,177465080,4676644,10404800,14620096,128273400,39465276,111635404,(-9866319),1595400,1734132,493624,93729996,(-62601936),34529036,34544404]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr3,Bfr77,Bfr22,Bfr13,Bfr24,Bfr141,Bfr112,Bfr167,Bfr14,Bfr85,Bfr42,Bfr201,Bfr202,Bfr50,Bfr203],[16,86499840,415280,334940336,14800444,18706576,41619200,69088808,(-64142292),2534824,33307275,6381600,6936528,10608424,29596888,1974496,331772664,291090204]⟩,⟨[Bfr71,Bfr1,Bfr72,Bfr2,Bfr20,Bfr22,Bfr13,Bfr24,Bfr74,Bfr207,Bfr141,Bfr112,Bfr167,Bfr14,Bfr85,Bfr42,Bfr208,Bfr209],[12,64874880,311460,196965176,25498980,14029932,31214400,51816606,222513372,123362804,310881360,226426060,(-44407677),4786200,5202396,7956318,74015772,2961744]⟩,⟨[Bfr71,Bfr1,Bfr64,Bfr72,Bfr3,Bfr77,Bfr22,Bfr13,Bfr9,Bfr210,Bfr79,Bfr74,Bfr207,Bfr141,Bfr211,Bfr112,Bfr212,Bfr85],[84,454124160,33503400,2180220,915736920,91160172,98209524,218500800,307022016,20732208,241810828,1065185644,319041952,644887064,18026068,700408212,144996075,36416772]⟩,⟨[Bfr71,Bfr1,Bfr64,Bfr72,Bfr3,Bfr77,Bfr22,Bfr13,Bfr9,Bfr210,Bfr79,Bfr74,Bfr207,Bfr141,Bfr211,Bfr112,Bfr85,Bfr213],[84,454124160,33503400,2180220,915736920,91160172,98209524,218500800,307022016,20732208,241810828,1065185644,319041952,644887064,18026068,700408212,36416772,144996075]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr10,Bfr90,Bfr74,Bfr157,Bfr154,Bfr214,Bfr129,Bfr215],[4,1595400,103820,34628894,36706486,5183514,9860158,10404800,987248,14620096,32062439,22202281,4028551,4114041,(-9860158),(-25096588),(-21624960),1734132]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr2,Bfr3,Bfr5,Bfr83,Bfr13,Bfr8,Bfr9,Bfr10,Bfr90,Bfr74,Bfr157,Bfr154,Bfr130,Bfr131,Bfr215],[4,1595400,103820,34628894,36706486,5183514,9860158,10404800,987248,14620096,32062439,22202281,4028551,4114041,(-9860158),(-17888268),7208320,1734132]⟩,⟨[Bfr71,Bfr64,Bfr72,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr207,Bfr141,Bfr211,Bfr216,Bfr133,Bfr215],[24,9572400,622920,213597599,214414681,104258191,31101084,59160948,62428800,5923488,87720576,10608424,6337175,(-95855090),36694142,20829768,129749760,10404792]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr79,Bfr220,Bfr292,Bfr15,Bfr100,Bfr97,Bfr293],[20,11092842060,16774156040,6439979908,2783119996,6563359932,11140341020,5103692860,5324764000,495323900,2795692980,5591398480,8179128684,2431628524,704784540,3038689603,887427340,3038689603]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr79,Bfr220,Bfr292,Bfr105,Bfr297,Bfr104,Bfr293],[20,11092842060,16774156040,6439979908,2783119996,6563359932,11140341020,5103692860,5324764000,495323900,2795692980,5591398480,8179128684,2431628524,3038689603,704784540,887427340,3038689603]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr20,Bfr77,Bfr5,Bfr134,Bfr14,Bfr9,Bfr221,Bfr79,Bfr220,Bfr292,Bfr109,Bfr297,Bfr108,Bfr293],[20,11092842060,16774156040,6439979908,919324676,8427155252,11140341020,5103692860,5324764000,495323900,2795692980,3727603160,8179128684,2431628524,3038689603,704784540,887427340,3038689603]⟩]
private theorem Bfrk14:FQ.allOk 17 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr278,Bfr2,Bfr3,Bfr4,Bfr302,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr10,Bfr79,Bfr279,Bfr292,Bfr303,Bfr304,Bfr123,Bfr293],[24,20128987248,10411417728,3853101611,619301453,12129806318,4885828526,6389716800,594388680,3354831576,15577770240,11902268256,13311410472,2023473616,845741448,17759481216,1064912808,2975567064]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr289,Bfr364,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr181,Bfr57,Bfr50,Bfr365],[6,3327852618,23369739630,5551712321,1810994448,1597429200,102002287,6820105444,7155082146,19149280734,(-1435507333),211435362,266228202,46594883,18002516116,4566309802,9884869206,6820105444]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr366,Bfr300,Bfr335,Bfr15,Bfr85,Bfr336,Bfr181,Bfr57,Bfr203,Bfr50,Bfr367,Bfr337],[4,2218568412,5223698596,5809188812,1207329632,1064952800,495323900,3226077628,507514901,140956908,177485468,99064780,1373543488,4812246176,8034127948,6589912804,495323900,1224027444]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr289,Bfr366,Bfr300,Bfr335,Bfr15,Bfr85,Bfr181,Bfr57,Bfr203,Bfr50,Bfr367,Bfr346],[4,2218568412,6412475956,2738180632,1207329632,1064952800,99064780,99064780,3226077628,111255781,140956908,177485468,2958579968,2236561896,3279018508,6589912804,99064780,559138596]⟩,⟨[Bfr278,Bfr8,Bfr2,Bfr3,Bfr5,Bfr14,Bfr221,Bfr366,Bfr320,Bfr300,Bfr335,Bfr15,Bfr85,Bfr224,Bfr386,Bfr50,Bfr367,Bfr389],[6,3327852618,1264586120,8713783218,1810994448,1597429200,2516129316,4399959662,(-632298970),3574518502,(-765553929),211435362,266228202,1677421422,3767660692,9884869206,4399959662,148597170]⟩,⟨[Bfr400,Bfr8,Bfr64,Bfr226,Bfr3,Bfr5,Bfr13,Bfr9,Bfr7,Bfr364,Bfr257,Bfr95,Bfr215,Bfr50,Bfr57,Bfr406,Bfr365,Bfr262],[4,1350427464,151930212,5571406256,6900918704,277907320,689677620,101362124,584447052,2885123288,(-1329813463),172635316,114939604,6743461748,2686311048,2885123288,2885123288,8456557624]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr279,Bfr220,Bfr282,Bfr421,Bfr423],[20,759651060,863176580,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,6752137320,14391805924,1185615607,574698020,10944056432]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr279,Bfr220,Bfr285,Bfr424,Bfr423],[20,759651060,863176580,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,6752137320,14391805924,1185615607,574698020,10944056432]⟩,⟨[Bfr420,Bfr97,Bfr2,Bfr3,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr279,Bfr220,Bfr290,Bfr288,Bfr15,Bfr424,Bfr423],[8,345270632,1678760824,5029800310,2357443199,3479827006,2924012366,1379355240,202724248,1168894104,1790874032,2700854928,5298111686,1146526709,244940901,303860424,229879208,4148317231]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr3,Bfr21,Bfr5,Bfr14,Bfr7,Bfr425,Bfr40,Bfr90,Bfr279,Bfr74,Bfr287,Bfr91,Bfr290,Bfr291,Bfr424],[4,151930212,172635316,8018567808,2537531248,277907320,689677620,584447052,101362124,2382224676,101362124,1350427464,1722343700,1499261388,781601164,4101468776,811256889,114939604]⟩,⟨[Bfr420,Bfr8,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr40,Bfr220,Bfr74,Bfr294,Bfr15,Bfr426,Bfr100,Bfr427,Bfr429],[3,1012820598,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,3334761577,629535309,(-383036279),113947659,129476487,1368007054,86204703,1368007054]⟩,⟨[Bfr420,Bfr8,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr40,Bfr220,Bfr74,Bfr294,Bfr105,Bfr297,Bfr45,Bfr430,Bfr429],[3,1012820598,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,3334761577,629535309,(-383036279),1368007054,113947659,129476487,86204703,1368007054]⟩,⟨[Bfr420,Bfr8,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr40,Bfr220,Bfr74,Bfr294,Bfr109,Bfr297,Bfr431,Bfr432,Bfr429],[3,1012820598,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,3334761577,629535309,(-383036279),1368007054,113947659,129476487,86204703,1368007054]⟩,⟨[Bfr420,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr221,Bfr40,Bfr279,Bfr74,Bfr294,Bfr303,Bfr437,Bfr304,Bfr438,Bfr429,Bfr439],[3,905367763,929711312,721280822,517258215,76021593,202437503,235897786,1542937714,1012820598,629535309,(-383036279),113947659,129476487,538888167,86204703,1368007054,952173502]⟩,⟨[Bfr420,Bfr2,Bfr3,Bfr302,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr110,Bfr294,Bfr111,Bfr437,Bfr304,Bfr438,Bfr308,Bfr440,Bfr310],[30,6295353090,20044799190,1284821907,6727469306,4643164406,5172582150,760215930,4383352890,10073666430,(-3830362790),16001652743,1294764870,5388881670,862047030,1139476590,3018858930,(-10128205980)]⟩,⟨[Bfr420,Bfr2,Bfr3,Bfr302,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr110,Bfr294,Bfr111,Bfr437,Bfr438,Bfr308,Bfr440,Bfr311,Bfr312],[30,6295353090,20044799190,1284821907,6727469306,4643164406,5172582150,760215930,4383352890,10073666430,(-3830362790),16001652743,1294764870,862047030,1139476590,3018858930,(-2012813010),3376068660]⟩,⟨[Bfr420,Bfr2,Bfr3,Bfr302,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr110,Bfr279,Bfr294,Bfr111,Bfr437,Bfr438,Bfr429,Bfr308,Bfr313],[6,1259070618,2801416266,15455667,1828511290,1411650310,1034516430,152043186,876670578,2014733286,947864862,(-766072558),2234295691,258952974,172409406,603771786,227895318,1077776334]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr220,Bfr74,Bfr136,Bfr441,Bfr288,Bfr15,Bfr424],[12,4051282392,517905948,15935263504,5213305082,8574021076,7740299116,2069032860,304086372,1753341156,2686311048,7250165704,2518141236,6665911354,(-7899616130),2044551635,455790636,344818812]⟩,⟨[Bfr420,Bfr8,Bfr95,Bfr97,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr220,Bfr441,Bfr321,Bfr430],[20,6752137320,759651060,863176580,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,7639668604,(-10944056432),1185615607,574698020]⟩,⟨[Bfr420,Bfr8,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr220,Bfr441,Bfr322,Bfr15,Bfr426,Bfr442],[20,6752137320,4196902060,9134920648,4586106836,6466871352,9846094224,8456557624,3448388100,506810620,2922235260,4477185080,7639668604,(-10944056432),1185615607,759651060,863176580,574698020]⟩,⟨[Bfr420,Bfr8,Bfr95,Bfr3,Bfr20,Bfr5,Bfr14,Bfr9,Bfr221,Bfr90,Bfr220,Bfr443,Bfr441,Bfr146,Bfr45,Bfr427,Bfr150,Bfr151],[4,1350427464,151930212,119060832,544201772,3668836256,689677620,101362124,584447052,505805648,1552851380,1695464468,(-2201270116),239199593,172635316,114939604,2534844880,2514080164]⟩,⟨[Bfr420,Bfr8,Bfr95,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr221,Bfr90,Bfr74,Bfr441,Bfr300,Bfr146,Bfr45,Bfr427,Bfr153],[12,4051282392,455790636,5783916872,15679221860,4224650896,3390928936,2069032860,304086372,1753341156,1517416944,5149252556,(-1517416944),5514232668,(-130133455),517905948,344818812,8415028192]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr3,Bfr422,Bfr5,Bfr14,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr170,Bfr171,Bfr57,Bfr337,Bfr203],[4,1350427464,172635316,6900918704,506810620,277907320,689677620,2849688852,619558801,151930212,114939604,101362124,6743461748,1346191032,2005259600,4152832168,1240071180,8966850728]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr5,Bfr14,Bfr74,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr171,Bfr57,Bfr338,Bfr337,Bfr339],[2,675213732,86317658,138953660,344838810,673095516,253405310,1931655046,246428073,75965106,57469802,50681062,2698635358,836344904,2076416084,4230020054,620035590,4123554868]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr5,Bfr14,Bfr425,Bfr74,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr50,Bfr171,Bfr57,Bfr338,Bfr346,Bfr339],[2,675213732,86317658,138953660,344838810,50681062,470371268,50681062,1526206550,94384887,75965106,57469802,2901359606,1241793400,758708472,2000053326,292223526,2349717698]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr3,Bfr422,Bfr5,Bfr14,Bfr425,Bfr300,Bfr335,Bfr15,Bfr424,Bfr50,Bfr170,Bfr171,Bfr57,Bfr346,Bfr203],[4,1350427464,172635316,3758692860,101362124,277907320,689677620,101362124,2849688852,214110305,151930212,114939604,6743461748,940742536,3221605088,1517416944,584447052,4101468776]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr5,Bfr14,Bfr425,Bfr74,Bfr441,Bfr360,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr57,Bfr361,Bfr151],[72,24307694352,3107435688,5002331760,12414197160,1240071180,89301476488,4162306440,35015161316,199679657480,(-38617754557),2734743816,2068912872,584447052,32080834976,42509128344,77358216556,75044147300]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr5,Bfr14,Bfr425,Bfr74,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr181,Bfr57,Bfr362,Bfr203],[768,259282073088,33145980672,53358205440,132418103040,61585582564,584176668316,92756092004,732652443592,91214719755,29170600704,22068403968,6234101888,710567987300,330259537208,453430702336,48358156644,1574260683340]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr20,Bfr5,Bfr14,Bfr74,Bfr441,Bfr360,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr181,Bfr57,Bfr363,Bfr361],[48,16205129568,2071623792,144195347396,3334887840,8276131440,225116888372,1948156840,61585582564,284434910160,(-74167882403),1823162544,1379275248,389631368,89925001460,28339418896,826714120,251876708124]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr2,Bfr3,Bfr5,Bfr14,Bfr425,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr181,Bfr57,Bfr203],[6,2025641196,258952974,4941678320,7147860841,416860980,1034516430,103339265,346858870,4968251018,429266424,227895318,172409406,48703921,10115192622,3335748832,3542427362,8143132502]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr20,Bfr5,Bfr14,Bfr23,Bfr74,Bfr441,Bfr360,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr181,Bfr368,Bfr361],[4,1350427464,172635316,11155118408,277907320,689677620,4152832168,17898580156,506810620,4959899772,23702909180,(-5707018569),151930212,114939604,101362124,6632589580,1240071180,16339458752]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr2,Bfr3,Bfr5,Bfr14,Bfr23,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr368,Bfr369,Bfr203],[5,1688034330,215794145,2728169920,8626148380,347384150,862097025,10627282086,1678944405,6919999875,1400143530,189912765,143674505,335788881,8429327185,5313641043,209086226,22074792565]⟩]
private theorem Bfrk15:FQ.allOk 17 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr420,Bfr8,Bfr97,Bfr20,Bfr5,Bfr14,Bfr23,Bfr74,Bfr441,Bfr360,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr181,Bfr370,Bfr361],[48,16205129568,2071623792,144195347396,3334887840,8276131440,28339418896,225116888372,1948156840,61585582564,284434910160,(-74167882403),1823162544,1379275248,389631368,89925001460,826714120,251876708124]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr2,Bfr3,Bfr5,Bfr14,Bfr23,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr452,Bfr50,Bfr156,Bfr368,Bfr203],[1,337606866,43158829,336547758,1725229676,69476830,172419405,1038208042,(-82383571),547655071,175485593,37982553,28734901,25340531,1685865437,209086226,310017795,2324096253]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr21,Bfr5,Bfr14,Bfr425,Bfr23,Bfr441,Bfr360,Bfr300,Bfr335,Bfr15,Bfr424,Bfr50,Bfr374,Bfr151,Bfr375],[20,6752137320,863176580,1207068960,1389536600,3448388100,506810620,7587084720,506810620,4000106652,31262492108,(-4056284445),759651060,574698020,32510239780,2922235260,16418040652,12703925984]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr2,Bfr3,Bfr5,Bfr14,Bfr425,Bfr23,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr50,Bfr374,Bfr203,Bfr151],[2,675213732,86317658,470371268,1879346430,138953660,344838810,50681062,758708472,50681062,1526206550,94384887,75965106,57469802,3371730874,292223526,2000053326,1241793400]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr5,Bfr14,Bfr221,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr224,Bfr453,Bfr454,Bfr170,Bfr171,Bfr50,Bfr361],[4,1350427464,172635316,277907320,689677620,1343155524,2892967670,8635624192,(-1207032999),151930212,114939604,758708472,2386157050,50681062,5611694512,9670541370,4357304698,366758952]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr226,Bfr422,Bfr5,Bfr14,Bfr221,Bfr300,Bfr335,Bfr15,Bfr424,Bfr224,Bfr454,Bfr170,Bfr50,Bfr455,Bfr203],[84,28358976744,3625341636,63978853420,34504593520,5836053720,14483230020,28206266004,59843465892,2367711801,3190534452,2413731684,15932877912,3450459352,81605842072,141612696708,4772314100,198605963128]⟩,⟨[Bfr420,Bfr97,Bfr422,Bfr5,Bfr14,Bfr221,Bfr279,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr224,Bfr453,Bfr170,Bfr171,Bfr50,Bfr456],[4,172635316,4015795416,277907320,689677620,1343155524,1350427464,(-565336064),368589260,(-608532641),151930212,114939604,758708472,3450459352,7740299116,5845478684,3293002396,101362124]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr2,Bfr3,Bfr5,Bfr14,Bfr221,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr224,Bfr457,Bfr454,Bfr181,Bfr50],[4,1350427464,172635316,2512070220,4772314100,277907320,689677620,1343155524,2709588194,8268865240,(-1115343261),151930212,114939604,758708472,2202777574,50681062,3875467382,6743461748]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr3,Bfr5,Bfr14,Bfr7,Bfr74,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr454,Bfr181,Bfr55,Bfr192,Bfr57],[4,1350427464,172635316,16095494616,277907320,689677620,584447052,11323180516,4912365768,12674420388,(-1115343261),151930212,114939604,50681062,10483800104,(-4579718768),4405555148,2686311048]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr226,Bfr3,Bfr5,Bfr14,Bfr221,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr224,Bfr465,Bfr50,Bfr203,Bfr466],[4,1350427464,172635316,1187862068,6799556580,277907320,689677620,1343155524,(-836344904),1176999044,575239717,151930212,114939604,758708472,50681062,7757082988,6762331912,329534284]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr3,Bfr422,Bfr5,Bfr14,Bfr221,Bfr220,Bfr441,Bfr335,Bfr15,Bfr424,Bfr224,Bfr467,Bfr50,Bfr203,Bfr456],[16,5401709856,690541264,30961196464,4533241684,1111629280,2758710480,5372622096,1025249608,(-6212002508),2423683557,607720848,459758416,3034833888,1678760824,28652607816,19431256484,405448496]⟩,⟨[Bfr420,Bfr8,Bfr97,Bfr2,Bfr20,Bfr5,Bfr14,Bfr221,Bfr74,Bfr468,Bfr441,Bfr300,Bfr335,Bfr15,Bfr424,Bfr224,Bfr469,Bfr470],[4,1350427464,172635316,3468589464,289643876,277907320,689677620,1343155524,7033105624,3935139908,10639540536,8388210292,(-1622153881),151930212,114939604,758708472,1672689808,101362124]⟩,⟨[Bfr420,Bfr8,Bfr95,Bfr97,Bfr2,Bfr5,Bfr14,Bfr7,Bfr425,Bfr221,Bfr90,Bfr74,Bfr468,Bfr441,Bfr395,Bfr300,Bfr396,Bfr424],[12,4051282392,455790636,517905948,3614506084,833721960,2069032860,298099017,304086372,1455242139,1716149622,2440390998,3232669474,8285945172,4018461156,12190279004,2433770667,344818812]⟩,⟨[Bfr420,Bfr8,Bfr95,Bfr97,Bfr2,Bfr5,Bfr14,Bfr7,Bfr425,Bfr221,Bfr90,Bfr74,Bfr468,Bfr441,Bfr395,Bfr300,Bfr424,Bfr397],[12,4051282392,455790636,517905948,3614506084,833721960,2069032860,298099017,304086372,1455242139,1716149622,2440390998,3232669474,8285945172,4018461156,12190279004,344818812,2433770667]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr2,Bfr3,Bfr20,Bfr5,Bfr134,Bfr14,Bfr9,Bfr221,Bfr90,Bfr443,Bfr441,Bfr395,Bfr398,Bfr310,Bfr471],[6,227895318,258952974,2835086590,2112952708,2688369970,3818474875,249581951,1034516430,152043186,876670578,758708472,1576015972,(-2334724444),1185615607,(-2420556806),(-2025641196),172409406]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr2,Bfr3,Bfr20,Bfr5,Bfr134,Bfr14,Bfr9,Bfr221,Bfr90,Bfr443,Bfr441,Bfr395,Bfr311,Bfr312,Bfr471],[6,227895318,258952974,2835086590,2112952708,2688369970,3818474875,249581951,1034516430,152043186,876670578,758708472,1576015972,(-2334724444),1185615607,(-1745343074),675213732,172409406]⟩,⟨[Bfr420,Bfr95,Bfr97,Bfr2,Bfr3,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr468,Bfr443,Bfr441,Bfr395,Bfr399,Bfr313,Bfr471],[24,911581272,1035811896,12275375174,7516782018,14572519803,1699707501,4138065720,608172744,3506682312,5372622096,1636408511,5602684191,(-6066080754),1469645406,1579662440,8102564784,689637624]⟩]
private theorem Bfrk16:FQ.allOk 17 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr16,Bfr74,Bfr94,Bfr14,Bfr95,Bfr96,Bfr97,Bfr98],[30,162187200,223710296,261936562,171769762,75902724,110977554,78036000,7404360,109650720,13260530,124774194,35365234,74052738,11965500,778650,46257573,13005990,46257573]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr16,Bfr74,Bfr94,Bfr102,Bfr103,Bfr15,Bfr104,Bfr98],[30,162187200,223710296,261936562,171769762,75902724,110977554,78036000,7404360,109650720,13260530,124774194,35365234,74052738,46257573,11965500,778650,13005990,46257573]⟩,⟨[Bfr71,Bfr1,Bfr2,Bfr3,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr24,Bfr79,Bfr16,Bfr74,Bfr94,Bfr106,Bfr103,Bfr107,Bfr108,Bfr98],[30,162187200,223710296,261936562,171769762,75902724,110977554,78036000,7404360,109650720,13260530,124774194,35365234,74052738,46257573,11965500,778650,13005990,46257573]⟩,⟨[Bfr71,Bfr2,Bfr3,Bfr4,Bfr77,Bfr5,Bfr78,Bfr13,Bfr8,Bfr9,Bfr10,Bfr79,Bfr73,Bfr116,Bfr117,Bfr118,Bfr119,Bfr120,Bfr98],[6,51815106,51315420,10001924,13278212,7775271,14790237,15607200,1480872,21930144,1363470,17726692,32437440,5404889,2393100,155730,45389970,2601198,7751226]⟩,⟨[Bfr420,Bfr8,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr220,Bfr294,Bfr15,Bfr426,Bfr96,Bfr427,Bfr428],[5,1688034330,1049225515,2283730162,1146526709,1616717838,2461523556,2114139406,862097025,126702655,730558815,1119296270,1909917151,1185615607,189912765,215794145,684003527,143674505,684003527]⟩,⟨[Bfr420,Bfr8,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr220,Bfr294,Bfr102,Bfr297,Bfr45,Bfr430,Bfr428],[5,1688034330,1049225515,2283730162,1146526709,1616717838,2461523556,2114139406,862097025,126702655,730558815,1119296270,1909917151,1185615607,684003527,189912765,215794145,143674505,684003527]⟩,⟨[Bfr420,Bfr8,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr220,Bfr294,Bfr106,Bfr297,Bfr431,Bfr432,Bfr428],[5,1688034330,1049225515,2283730162,1146526709,1616717838,2461523556,2114139406,862097025,126702655,730558815,1119296270,1909917151,1185615607,684003527,189912765,215794145,143674505,684003527]⟩,⟨[Bfr420,Bfr2,Bfr3,Bfr20,Bfr422,Bfr5,Bfr134,Bfr14,Bfr9,Bfr7,Bfr90,Bfr279,Bfr292,Bfr426,Bfr434,Bfr435,Bfr304,Bfr436,Bfr428],[10,2098451030,4567460324,2293053418,3233435676,3737431505,3042663205,1724194050,253405310,1461117630,2238592540,3376068660,1185615607,18104786,379825530,413483504,7195902962,287349010,1368007054]⟩]
private theorem Bfrk17:FQ.allOk 18 Bfrc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalA64At64x65_0:Rules53 .a 64 ⟨18650133,17480972,-16417866,4930079,8636101,8635801,0,0,5406240,50,246812,3655024,-8176213,2601200,398850,25955,433533⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 un ezr z0x0 z0x1 z0x2 z0x3 z0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pos um ut erz az z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz av ezr erz hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz ut erz az z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (17) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz h.limit ut z0x0 z0x1 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hr h.bi h.cz ut z0x0 z0x1 d0x0 d1x0 d1x3 d2x0 d3x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d0x0 d1x3 d2x0 d2x1 d2x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un uv ezr z0x0 z0x1 d0x0 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.pay.pole.1 ut rb ezr erz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.pole.1 ut rb ezr erz z0x0 z0x1
  ·rcases h.neg hz with d0x0|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk z0x0 z0x1 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos un ut uv z0x0 z0x1 z0x2 d0x0 d0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.pay.pos un ut uv kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos un ut uv kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 11 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 13 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 2 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 14 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 3 ζ h.q.he.1 h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu xmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 6 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu xmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 8 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur hk rv xmu y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 9 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ue cm ie hk xmu y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg ie high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 13 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 16 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut av high.eq g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 17 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d3x1 d4x0
        ·rcases step53 p (189) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 18 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 19 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d3x1 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 20 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 21 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 3 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 22 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 23 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 23 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 27 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av lm high.eq high.w2 g0x0 g0x1 y
theorem cLocalA64At64x65_1:Rules53 .a 64 ⟨1452297203,1754129611,-1647478201,510369286,850900773,-1361263040,-12191001,0,554642103,2199970842,24766195,139784649,-806519407,266238200,35239227,0,44371367⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 1 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x3 z0x4
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.pos ut erz az z0x0 z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 10 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d0x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pole.1 ut ue ezr erz z0x0 z0x1 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·rcases step53 e (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 13 ζ h.q.hc h.q.hL h.q.hv.2 h.q.hr h.b0 h.cz h.limit ut z0x0 z0x1 d0x0 d2x3 d3x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 4 h.q.hv.1 h.limit ez z0x0 d2x3 d3x0 d4x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 14 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d1x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 5 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 15 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 16 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ezr erz z0x0 z0x1 d0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.pay.floor rb ezr erz az z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor rb ezr erz az z0x0 z0x1
  ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 1 h.q.hv.1 ez kwz z0x0 d2x0
     ·rcases h.zeros60 with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d1x0 d3x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 r (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 2 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut ay z0x0 z0x2 d0x0 d1x0 d3x1 d4x0 d5x0
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut ez z0x0 z0x2 d1x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut z0x0 z0x2 d0x0 d1x0 d3x1 d3x2 d3x3
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 1 h.q.hv.1 ez kwz z0x0 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 d1x0 d2x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x0 z0x2 d0x0 d2x0 d3x0 d4x0
     ·rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 1 h.q.hv.1 ez kwz z0x0 d3x0
      ·rcases splitGap53 h.modT (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 25 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz uk ez z0x0 z0x2 d0x0 d1x2 d2x0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um uk z0x0 z0x2 d0x0 d3x0 d4x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x2 d0x0 d0x5 ve d1x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 Bfrk8 10 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 26 ζ h.q.hL h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 17 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 27 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 z0x2 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 28 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x1 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 19 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 21 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hs wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 22 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 29 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 0 ζ h.q.he.1 h.q.hi h.q.hr h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y d0x0
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 23 ζ h.q.hi h.b0 h.so h.cz h.pay.pos um ut uv cm ie hk lmu g0x0 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 24 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie g0x0 y d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 25 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk ue ie y d1x0 d1x1 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 26 ζ h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm ie hk y d0x0 d1x0 d2x1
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 27 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases splitGap53 h.q.hp (by decide) (22) with d0x0|d0x0
    ·rcases step53 r (44) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 8 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 30 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos un ut av hg la high.eq wax0 wax2 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 30 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 2 h.q.hv.1 h.q.hv.2 h.q.ha hg ie lm d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
        ·rcases step53 k (52) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 9 h.q.hv.1 h.q.hv.2 ie lm high.eq g0x0 wax0 d5x0
         ·rcases splitGap53 h.modT (by decide) (5) with d6x0|d6x0
          ·rcases step53 i (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 0 ζ h.q.hc h.b0 h.cz lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 1 ζ h.q.hc h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 p (27) with d7x0|d7x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 10 h.pay.floor high.eq high.w5 g0x0 wax0 d1x0 d5x0 d7x0 d8x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 2 ζ h.q.hc h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d8x0
           ·rcases step53 i (0) with d8x0|d8x0
            ·rcases step53 k (53) with d9x0|d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 2 lm high.eq g0x0 wax0 d1x0 d2x0 d8x0 d9x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 3 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz h.pay.floor g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d4x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk9 31 ζ h.q.hc h.b0 h.cz ie g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d5x0 d6x0 d7x0 d8x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 3 h.q.he.2 h.q.hv.1 h.q.hv.2 hg lm d1x0 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d0x0 d3x4
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 p (48) with d3x0|d3x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d4x0 d5x0
         ·rcases step53 r (44) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 3 h.q.hv.1 ya hg ie lm d1x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 4 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d2x0 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.hv.2 h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 6 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d3x0 d4x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ay high.eq g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d5x0 d6x0
          ·rcases splitGap53 h.modT (by decide) (5) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ya g0x0 wax0 wax1 wax2 d0x1 d1x0 d2x0 d4x0 d5x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ya g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d0x0 d5x4
      ·rcases splitGap53 h.modT (by decide) (4) with d3x0|d3x0
       ·rcases step53 p (97) with d4x0|d4x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d5x0 d6x0
          ·rcases step53 r (44) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 3 h.q.hv.1 ya hg ie lm d1x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 7 ζ h.q.hc h.q.hv.1 h.b0 h.cz um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d3x0 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz um uv high.eq g0x0 wax0 wax1 wax2 d0x1 d3x0 d4x0 d5x0
        ·rcases step53 k (53) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 9 ζ h.q.hc h.q.hv.1 h.b0 h.cz um ie high.eq high.w5 g0x0 wax0 wax1 wax2 d0x1 d1x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz uv high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d2x2 d3x0 d5x0
       ·rcases step53 k (53) with d4x0|d4x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk6 0 h.q.hv.1 ay ie lm high.eq g0x0 wax0 d1x0 d4x0 d5x0
         ·rcases step53 r (44) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 3 h.q.hv.1 ya hg ie lm d1x0 d5x0 d6x0
          ·rcases step53 e (0) with d7x0|d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 4 h.q.hv.1 ie high.w5 g0x0 wax0 d4x0 d6x0 d7x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 11 ζ h.q.hc h.b0 h.cz h.pay.floor uv ie high.eq high.w5 g0x0 wax0 wax1 wax2 d2x0 d3x0 d6x0 d7x0
        ·rcases step53 r (44) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk2 0 hg high.eq wax0 d2x2 d4x0 d5x0
         ·rcases splitGap53 h.q.hp (by decide) (22) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 12 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d0x1 d2x0 d4x0 d5x0 d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 13 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq g0x0 wax0 wax1 wax2 d2x0 d3x0 d4x0 d6x0
    ·rcases splitGap53 h.q.hp (by decide) (21) with d1x0|d1x0
     ·rcases step53 r (42) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 5 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 14 ζ h.q.hc h.b0 h.cz ut av high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk4 6 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d1x0 d3x0 d3x1
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 ay d3x1 d4x0
        ·rcases step53 p (189) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 16 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x3 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ya high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d2x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 17 ζ h.q.hc h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x2 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 18 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (53) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk5 11 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 19 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk3 0 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 20 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 20 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 wax1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 22 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 23 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 24 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 25 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalA64At64x65
