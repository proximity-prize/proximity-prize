import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1928790603 (.sub (.v 0) (.v 1))) (.mul 1928790603 (.v 1))) (.mul (-1844812226) (.v 2))) (.mul 481256330 (.v 3))) (.mul 1042584353 (.sub (.v 4) (.v 5)))) (.mul (-1523836443) (.v 6))) (.mul (-361173057) (.sub (.v 7) (.v 5)))) (.mul 43948048 (.v 8))) (.mul 27706190 (.v 9))) (.mul 159649042 (.v 10))) (.mul 2120 (.v 11))) (.mul 42384236 (.v 12))) (.mul 26244963 (.v 13))) (.mul 30115742 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr5:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr15:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr17:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr18:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr19:FQ.R:=.le (.neg (.v 15)) (.v 12)
private noncomputable def fr20:FQ.R:=.le (.mul (-2) (.v 15)) (.v 13)
private noncomputable def fr21:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def fr22:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fr23:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 15)
private noncomputable def fr24:FQ.R:=.le (.mul (-4) (.v 15)) (.v 14)
private noncomputable def fr25:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr26:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def fr29:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr30:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr32:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr33:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr34:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr35:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr36:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr37:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr39:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr40:FQ.R:=.le (.mul (-8) (.v 15)) (.v 14)
private noncomputable def fr41:FQ.R:=.le (.mul 3 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr42:FQ.R:=.le (.mul (-12) (.v 15)) (.v 14)
private noncomputable def fr43:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr44:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr45:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr47:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 15))
private noncomputable def fr48:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr49:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1928790603 (.sub (.v 0) (.v 1))) (.mul 1928790603 (.v 1))) (.mul (-1844812226) (.v 2))) (.mul 481256330 (.v 3))) (.mul 1042584353 (.sub (.v 4) (.v 5)))) (.mul (-1523836443) (.v 6))) (.mul (-361173057) (.sub (.v 7) (.v 5)))) (.mul 43948048 (.v 8))) (.mul 27706190 (.v 9))) (.mul 159649042 (.v 10))) (.mul (-514296099) (.v 17))) (.mul 2120 (.v 11))) (.mul 42384236 (.v 12))) (.mul 26244963 (.v 13))) (.mul 30115742 (.v 14))) (.k 0)
private noncomputable def fr50:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr51:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr52:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr53:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr54:FQ.R:=.le (.v 15) (.v 17)
private noncomputable def fr55:FQ.R:=.le (.add (.v 15) (.v 6)) (.v 4)
private noncomputable def fr56:FQ.R:=.le (.add (.mul (-12) (.v 15)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr57:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr58:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr59:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1928790603 (.sub (.v 0) (.v 1))) (.mul 1928790603 (.v 1))) (.mul (-1844812226) (.v 2))) (.mul 481256330 (.v 3))) (.mul 1042584353 (.sub (.v 4) (.v 5)))) (.mul (-1523836443) (.v 6))) (.mul (-361173057) (.sub (.v 7) (.v 5)))) (.mul 43948048 (.v 8))) (.mul 27706190 (.v 9))) (.mul 159649042 (.v 10))) (.mul (-514296099) (.v 16))) (.mul 2120 (.v 11))) (.mul 42384236 (.v 12))) (.mul 26244963 (.v 13))) (.mul 30115742 (.v 14))) (.k 0)
private noncomputable def fr60:FQ.R:=.le (.sub (.v 16) (.v 15)) (.v 8)
private noncomputable def fr61:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr62:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr63:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr64:FQ.R:=.le (.sub (.v 17) (.v 15)) (.v 8)
private noncomputable def fr65:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def fr66:FQ.R:=.le (.mul 2 (.v 15)) (.v 17)
private noncomputable def fr67:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr68:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr69:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr70:FQ.R:=.le (.mul (-9) (.v 15)) (.v 14)
private noncomputable def fr71:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 15))) (.v 14)
private noncomputable def fr72:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr73:FQ.R:=.le (.mul 5 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr74:FQ.R:=.le (.mul 7 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr75:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr76:FQ.R:=.le (.sub (.v 18) (.v 15)) (.v 12)
private noncomputable def fr77:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr78:FQ.R:=.le (.v 18) (.v 15)
private noncomputable def fr79:FQ.R:=.le (.mul (-5) (.v 15)) (.v 14)
private noncomputable def fr80:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr81:FQ.R:=.le (.v 15) (.v 16)
private noncomputable def fr82:FQ.R:=.le (.sub (.v 17) (.v 15)) (.v 12)
private noncomputable def fr83:FQ.R:=.le (.sub (.v 17) (.mul 2 (.v 15))) (.v 13)
private noncomputable def fr84:FQ.R:=.le (.v 17) (.v 15)
private noncomputable def fr85:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr86:FQ.R:=.le (.v 18) (.mul 2 (.v 15))
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.v 15)) (.v 12)
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.v 15)) (.v 14)
private noncomputable def fr89:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr90:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr91:FQ.R:=.le (.v 15) (.v 13)
private noncomputable def fr92:FQ.R:=.le (.mul 9 (.v 15)) (.v 14)
private noncomputable def fr93:FQ.R:=.eq (.v 17) (.v 15)
private noncomputable def fr94:FQ.R:=.le (.v 18) (.mul 3 (.v 15))
private noncomputable def fr95:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def fr97:FQ.R:=.le (.mul 3 (.v 15)) (.v 13)
private noncomputable def fr98:FQ.R:=.eq (.v 16) (.v 15)
private noncomputable def fr99:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr100:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr101:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr102:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr103:FQ.R:=.le (.neg (.v 15)) (.v 13)
private noncomputable def fr104:FQ.R:=.le (.add (.mul (-3) (.v 15)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.v 15)) (.v 16)
private noncomputable def fr106:FQ.R:=.le (.add (.mul (-3) (.v 15)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr107:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 16)) (.v 4))
private noncomputable def fr108:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr109:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 15))
private noncomputable def fr111:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 15))
private noncomputable def fr112:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr113:FQ.R:=.le (.mul (-6) (.v 15)) (.v 14)
private noncomputable def fr114:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 15))
private noncomputable def fr115:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 28))
private noncomputable def fr116:FQ.R:=.le (.mul 2 (.add (.k 28) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr117:FQ.R:=.le (.mul (-3) (.v 15)) (.v 14)
private noncomputable def fr118:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 15))
private noncomputable def fr119:FQ.R:=.le (.mul 0 (.v 15)) (.v 14)
private noncomputable def fr120:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 15))
private noncomputable def fr121:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr122:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr123:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr124:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr125:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr126:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr127:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr128:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr129:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr130:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr131:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 15))
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 20))
private noncomputable def fr133:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr135:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr136:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 5))
private noncomputable def fr137:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr138:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr139:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr140:FQ.R:=.le (.mul 4 (.add (.k 5) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr141:FQ.R:=.eq (.v 3) (.k 64)
private noncomputable def fr142:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr143:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 1)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 2))
private noncomputable def fr144:FQ.R:=.eq (.v 5) (.v 3)
private noncomputable def fr145:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 21))
private noncomputable def fr147:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1928790603 (.sub (.v 0) (.v 1))) (.mul 1928790603 (.v 1))) (.mul (-1844812226) (.v 2))) (.mul 481256330 (.v 3))) (.mul 1042584353 (.sub (.v 4) (.v 5)))) (.mul (-1523836443) (.v 6))) (.mul (-361173057) (.sub (.v 7) (.v 5)))) (.mul 43948048 (.v 8))) (.mul 27706190 (.v 9))) (.mul 159649042 (.v 10))) (.mul (-514296099) (.v 18))) (.mul 2120 (.v 11))) (.mul 42384236 (.v 12))) (.mul 26244963 (.v 13))) (.mul 30115742 (.v 14))) (.k 0)
private noncomputable def fr148:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr149:FQ.R:=.le (.sub (.v 18) (.v 15)) (.v 8)
private noncomputable def fr150:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 18)) (.v 16)) (.v 4))
private noncomputable def fr151:FQ.R:=.eq (.v 18) (.v 15)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr153:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr154:FQ.R:=.le (.v 15) (.v 18)
private noncomputable def fr155:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 18)))) (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def fr156:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr157:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr158:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 2))
private noncomputable def fr159:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 18)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr161:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr162:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 0))
private noncomputable def fr163:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr164:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 20))
private noncomputable def fr165:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr166:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr167:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr168:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr169:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 20))
private noncomputable def fr170:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr171:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 1))
private noncomputable def fr172:FQ.R:=.le (.v 16) (.k 4)
private noncomputable def fr173:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 16)
private noncomputable def fr174:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 2)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr175:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr176:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 15))
private noncomputable def fr178:FQ.R:=.le (.mul 8 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr179:FQ.R:=.eq (.v 17) (.mul 2 (.v 15))
private noncomputable def fr180:FQ.R:=.eq (.v 8) (.v 17)
private noncomputable def fr181:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 15))
private noncomputable def fr182:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 15))
private noncomputable def fr183:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr184:FQ.R:=.le (.mul 11 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr185:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 42))
private noncomputable def fr187:FQ.R:=.le (.mul 2 (.add (.k 42) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr188:FQ.R:=.eq (.v 17) (.mul 3 (.v 15))
private noncomputable def fr189:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 8))
private noncomputable def fr190:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 15))
private noncomputable def fr191:FQ.R:=.le (.mul 17 (.v 15)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr192:FQ.R:=.le (.mul 4 (.v 15)) (.v 17)
private noncomputable def fr193:FQ.R:=.le (.mul 4 (.v 15)) (.v 8)
private noncomputable def fr194:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 12372237934 (.sub (.v 0) (.v 1))) (.mul 9092008016 (.v 1))) (.mul (-23132837122) (.v 2))) (.mul 4989721157 (.v 3))) (.mul 6601094385 (.sub (.v 4) (.v 5)))) (.mul (-6200375407) (.v 6))) (.mul (-3198952252) (.sub (.v 7) (.v 5)))) (.mul 69220564 (.sub (.add (.sub (.v 14) (.v 15)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 230261166 (.v 8))) (.mul 960 (.v 9))) (.mul 2120 (.v 10))) (.mul 337998729 (.v 11))) (.mul 21642852 (.v 12))) (.mul 216536332 (.v 13))) (.k 0)
private noncomputable def fr195:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr196:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr197:FQ.R:=.le (.k 0) (.sub (.v 14) (.v 15))
private noncomputable def fr198:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr199:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 12372237934 (.sub (.v 0) (.v 1))) (.mul 9092008016 (.v 1))) (.mul (-23132837122) (.v 2))) (.mul 4989721157 (.v 3))) (.mul 6601094385 (.sub (.v 4) (.v 5)))) (.mul (-6200375407) (.v 6))) (.mul (-3198952252) (.sub (.v 7) (.v 5)))) (.mul 69220564 (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 230261166 (.v 8))) (.mul 960 (.v 9))) (.mul 2120 (.v 10))) (.mul 337998729 (.v 11))) (.mul 21642852 (.v 12))) (.mul 216536332 (.v 13))) (.k 0)
private noncomputable def fr200:FQ.R:=.eq (.v 14) (.k 64)
private noncomputable def fr201:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr202:FQ.R:=.le (.neg (.v 14)) (.v 11)
private noncomputable def fr203:FQ.R:=.le (.mul (-2) (.v 14)) (.v 12)
private noncomputable def fr204:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 14)
private noncomputable def fr205:FQ.R:=.le (.mul (-4) (.v 14)) (.v 13)
private noncomputable def fr206:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr208:FQ.R:=.le (.mul (-8) (.v 14)) (.v 13)
private noncomputable def fr209:FQ.R:=.le (.mul 3 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr210:FQ.R:=.le (.mul (-12) (.v 14)) (.v 13)
private noncomputable def fr211:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 14))
private noncomputable def fr212:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr213:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 12372237934 (.sub (.v 0) (.v 1))) (.mul 9092008016 (.v 1))) (.mul (-23132837122) (.v 2))) (.mul 4989721157 (.v 3))) (.mul 6601094385 (.sub (.v 4) (.v 5)))) (.mul (-6200375407) (.v 6))) (.mul (-3198952252) (.sub (.v 7) (.v 5)))) (.mul 69220564 (.sub (.add (.sub (.v 15) (.v 16)) (.mul 2 (.v 9))) (.mul 2 (.v 5))))) (.mul 230261166 (.v 8))) (.mul 2136008746 (.v 6))) (.mul 960 (.v 9))) (.mul (-3365748337) (.v 17))) (.mul 2120 (.v 10))) (.mul 337998729 (.v 11))) (.mul 21642852 (.v 12))) (.mul 216536332 (.v 13))) (.k 0)
private noncomputable def fr214:FQ.R:=.le (.v 14) (.v 17)
private noncomputable def fr215:FQ.R:=.le (.add (.mul (-12) (.v 14)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr216:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr217:FQ.R:=.le (.add (.v 14) (.v 6)) (.v 4)
private noncomputable def fr218:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr219:FQ.R:=.le (.sub (.v 17) (.v 14)) (.v 8)
private noncomputable def fr220:FQ.R:=.le (.mul 2 (.v 14)) (.v 17)
private noncomputable def fr221:FQ.R:=.le (.mul (-9) (.v 14)) (.v 13)
private noncomputable def fr222:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 14))) (.v 13)
private noncomputable def fr223:FQ.R:=.le (.mul 7 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr224:FQ.R:=.le (.sub (.v 18) (.v 14)) (.v 11)
private noncomputable def fr225:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 14))) (.v 12)
private noncomputable def fr226:FQ.R:=.le (.v 18) (.v 14)
private noncomputable def fr227:FQ.R:=.le (.mul (-5) (.v 14)) (.v 13)
private noncomputable def fr228:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr229:FQ.R:=.le (.v 18) (.mul 2 (.v 14))
private noncomputable def fr230:FQ.R:=.le (.mul 2 (.v 14)) (.v 11)
private noncomputable def fr231:FQ.R:=.le (.mul 2 (.v 14)) (.v 13)
private noncomputable def fr232:FQ.R:=.le (.v 14) (.v 12)
private noncomputable def fr233:FQ.R:=.le (.mul 9 (.v 14)) (.v 13)
private noncomputable def fr234:FQ.R:=.eq (.v 17) (.v 14)
private noncomputable def fr235:FQ.R:=.le (.v 18) (.mul 3 (.v 14))
private noncomputable def fr236:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr237:FQ.R:=.le (.mul 4 (.v 14)) (.v 11)
private noncomputable def fr238:FQ.R:=.le (.mul 3 (.v 14)) (.v 12)
private noncomputable def fr239:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr240:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr241:FQ.R:=.le (.add (.mul (-3) (.v 14)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr242:FQ.R:=.le (.neg (.v 14)) (.v 12)
private noncomputable def fr243:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr244:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr245:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr246:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr247:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 14))
private noncomputable def fr248:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 14))
private noncomputable def fr249:FQ.R:=.le (.mul (-6) (.v 14)) (.v 13)
private noncomputable def fr250:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 14))
private noncomputable def fr251:FQ.R:=.le (.mul (-3) (.v 14)) (.v 13)
private noncomputable def fr252:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 14))
private noncomputable def fr253:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr254:FQ.R:=.le (.mul 0 (.v 14)) (.v 13)
private noncomputable def fr255:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 14))
private noncomputable def fr256:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr257:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr258:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr259:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr260:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr261:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr262:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr263:FQ.R:=.eq (.v 4) (.k 64)
private noncomputable def fr264:FQ.R:=.le (.v 4) (.v 6)
private noncomputable def fr265:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 1))
private noncomputable def fr266:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.v 4))
private noncomputable def fr267:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr268:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr269:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 22))
private noncomputable def fr270:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr271:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr272:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 14))
private noncomputable def fr273:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr274:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr275:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr276:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr277:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr278:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr279:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 14))
private noncomputable def fr280:FQ.R:=.le (.mul 8 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr281:FQ.R:=.eq (.v 17) (.mul 2 (.v 14))
private noncomputable def fr282:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 14))
private noncomputable def fr283:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 14))
private noncomputable def fr284:FQ.R:=.le (.mul 11 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr285:FQ.R:=.eq (.v 17) (.mul 3 (.v 14))
private noncomputable def fr286:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 14))
private noncomputable def fr287:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 14))
private noncomputable def fr288:FQ.R:=.le (.mul 17 (.v 14)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr289:FQ.R:=.le (.mul 4 (.v 14)) (.v 17)
private noncomputable def fr290:FQ.R:=.le (.mul 4 (.v 14)) (.v 8)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr183,fr138],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr161,fr183,fr239],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr142,fr174,fr175,fr127],[3,1,1,2]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr67,fr68,fr69],[1,(-3),1]⟩]
private theorem frk3:FQ.allOk 5 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr141,fr142,fr143,fr144,fr138,fr145,fr146],[(-4),5,1,(-4),3,3,6]⟩,⟨[fr141,fr38,fr161,fr162,fr144,fr163,fr164],[(-2),2,4,(-1),(-2),1,3]⟩,⟨[fr141,fr38,fr142,fr143,fr144,fr138,fr169],[(-4),3,5,1,(-4),3,6]⟩,⟨[fr1,fr275,fr276,fr277,fr278,fr267],[1,2,1,1,(-3),1]⟩]
private theorem frk4:FQ.allOk 6 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr263,fr142,fr264,fr265,fr266,fr267,fr268,fr269],[(-7),10,12,(-6),1,(-6),2,10]⟩]
private theorem frk5:FQ.allOk 7 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,484926646,27706190,159649042,79972486,601430330,43948048,2120,79976726,842429387,4240,(-481252090),42384236,26244963,30115742]⟩]
private theorem frk6:FQ.allOk 15 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr194,fr1,fr195,fr196,fr2,fr4,fr197,fr6,fr3,fr8,fr9,fr46,fr7,fr12,fr13,fr198],[2,1757875252,6560459836,752643994,276884176,6429814086,162838109,460522332,4240,6755490304,6397904504,9979442314,675997458,43285704,433072664,24396981]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr15,fr16,fr17,fr2,fr6,fr18,fr7,fr19,fr20,fr8,fr9,fr21,fr22,fr23,fr24,fr25],[1710,(-14710849727),917212083492,481239692078,19444090384,75151162080,12766835526,3625200,72477043560,44878886730,506773363130,1529147131846,487304342818,398704212342,(-382937342027),51497918820,15166658990]⟩,⟨[fr0,fr15,fr3,fr5,fr6,fr18,fr26,fr7,fr19,fr20,fr27,fr8,fr9,fr22,fr23,fr24,fr28],[277,(-47300064876),28824142426,81059259432,12173609296,5749784354,641610092,587240,11740433372,7269854751,159574315248,57695495332,118023840345,217073333268,(-106948449886),8342060534,222823117622]⟩,⟨[fr0,fr15,fr16,fr2,fr29,fr6,fr7,fr19,fr20,fr8,fr9,fr21,fr22,fr23,fr24,fr30,fr31],[338,(-11336573785),276203811560,673819452,58658946336,14854440224,716560,14325871768,8870797494,56499562688,436829973126,54318671360,97773035200,(-84120523725),10179120796,4697570140,4345436384]⟩,⟨[fr0,fr15,fr17,fr3,fr5,fr6,fr26,fr7,fr19,fr20,fr27,fr8,fr9,fr22,fr23,fr24,fr32],[658,(-24641537525),46369918095,85913090500,250380911330,28917815584,797332464,1394960,27888827288,17269185654,118787277290,103777855503,443771728206,237580134420,(-166333369065),19816158236,7919337814]⟩,⟨[fr0,fr15,fr16,fr17,fr2,fr29,fr6,fr7,fr19,fr20,fr27,fr8,fr9,fr21,fr23,fr24,fr33],[58,(-1731043085),22588589920,14535812340,158483052,9259644436,2548986784,122960,2458285688,1522207854,10863323840,10501283148,48860904446,21727139520,(-14220596625),1746713036,724237984]⟩,⟨[fr0,fr15,fr1,fr17,fr3,fr4,fr6,fr7,fr19,fr20,fr27,fr8,fr9,fr22,fr23,fr24,fr34],[2,(-87015805),2532894422,25351825,319298084,203871342,87896096,4240,84768472,52489926,2077955770,783346967,22487374,2216495200,(-517690065),60231484,27706190]⟩,⟨[fr0,fr15,fr35,fr3,fr29,fr6,fr26,fr7,fr19,fr20,fr27,fr8,fr9,fr22,fr23,fr24,fr36],[574,(-19489129675),280531402170,62357185140,2956214440,25226179552,1096881272,1216880,24328551464,15064608762,66315668280,199190115144,297113159578,441444823540,(-143092642295),17286435908,6306354622]⟩,⟨[fr0,fr15,fr16,fr37,fr38,fr29,fr6,fr18,fr26,fr7,fr19,fr20,fr8,fr9,fr21,fr39,fr40],[38,(-1637913346),59588940972,15203576892,5955195620,2937345836,1670025824,661670500,130388240,80560,1610600968,997308594,10791798228,46452316106,661670500,(-7199158535),1144398196]⟩,⟨[fr0,fr15,fr17,fr2,fr29,fr5,fr6,fr18,fr7,fr19,fr20,fr8,fr9,fr21,fr22,fr41,fr42],[198,(-2347465521),68446758108,1948994356,31610510316,47099615968,8701713504,3536831264,419760,8392078728,5196502674,12299400004,170337010370,19452991712,15916160448,30895850863,5962916916]⟩,⟨[fr0,fr15,fr35,fr2,fr3,fr43,fr44,fr45,fr6,fr18,fr7,fr19,fr20,fr46,fr10,fr47,fr48],[468,(-35298759717),708296056284,8107097880,74715751656,187339272784,4859399040,116983016624,20567686464,4859399040,992160,19835822448,12282642684,335586724972,299462890368,79699867533,14094167256]⟩,⟨[fr59,fr15,fr50,fr37,fr35,fr2,fr3,fr43,fr60,fr7,fr19,fr61,fr55,fr62,fr23,fr42,fr13,fr63],[2296,(-116077323519),624213516158,61787232232,1788376859824,35481602636,141499723600,1677047574032,100904718208,4867520,97314205856,624213516158,1086138097146,9377269868,(-57907074021),69145743632,60258435048,539959562548]⟩,⟨[fr59,fr15,fr50,fr35,fr2,fr3,fr43,fr5,fr60,fr7,fr19,fr20,fr61,fr72,fr55,fr62,fr73,fr24],[328,(-15082411847),93204914174,340682598356,4262489432,13763758672,232278753432,10524715208,14414959744,695360,13902029408,8608347864,93204914174,154274160728,55406125566,1608380296,8944364933,9877963376]⟩,⟨[fr59,fr15,fr1,fr50,fr17,fr53,fr2,fr3,fr5,fr60,fr7,fr95,fr96,fr97,fr92,fr98,fr99,fr100],[1,(-5017412),1247372947,2120,842425147,2120,27706190,159649042,681411296,43948048,2120,(-481252090),42384236,26244963,30115742,470348051,1844803746,842423027]⟩,⟨[fr59,fr15,fr50,fr16,fr35,fr17,fr53,fr2,fr29,fr5,fr60,fr7,fr75,fr96,fr97,fr92,fr98,fr101],[1,(-5017412),240628165,244090962,1044447354,117275877,240628165,27706190,159649042,362113212,43948048,2120,281597632,42384236,26244963,30115742,470348051,724248004]⟩,⟨[fr59,fr15,fr1,fr50,fr35,fr53,fr2,fr29,fr43,fr60,fr7,fr75,fr90,fr96,fr97,fr92,fr98,fr102],[3,(-15052236),3259083648,721884495,4571509329,721884495,83118570,478947126,1086339636,131844144,6360,120544892,539189747,127152708,78734889,90347226,1411044153,2347473528]⟩,⟨[fr199,fr200,fr1,fr195,fr196,fr2,fr4,fr201,fr6,fr3,fr202,fr203,fr8,fr9,fr204,fr205,fr206],[4,(-2113),3515750504,13120919672,21464172616,553768352,12859628172,325676218,921044664,8480,1351994916,86571408,13510980608,32754693636,(-4989721157),866145328,48793962]⟩,⟨[fr199,fr200,fr195,fr37,fr196,fr2,fr4,fr43,fr201,fr6,fr3,fr202,fr203,fr9,fr207,fr208,fr206],[4,(-1525141958),13120919672,9995230104,7953192008,553768352,2864398068,17026731112,7081166522,921044664,8480,1351994916,86571408,32754693636,(-4989721157),866145328,6804284266]⟩,⟨[fr199,fr200,fr195,fr37,fr196,fr2,fr4,fr43,fr201,fr6,fr3,fr202,fr203,fr9,fr209,fr210,fr206],[4,(-3050281803),13120919672,9995230104,7953192008,553768352,2864398068,17026731112,7081166522,921044664,8480,1351994916,86571408,32754693636,4989721157,866145328,6804284266]⟩,⟨[fr199,fr200,fr1,fr195,fr35,fr2,fr201,fr6,fr3,fr202,fr203,fr27,fr8,fr46,fr10,fr211,fr212],[8,(-1414458077),19891129180,26241839344,9721413868,1107536704,553764512,1842089328,16960,2703989832,173142816,25719256344,14162333044,65509387272,13054804020,4464733541,1732290656]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr49,fr15,fr50,fr37,fr51,fr52,fr35,fr53,fr3,fr43,fr6,fr18,fr7,fr19,fr20,fr54,fr55,fr56,fr57],[1,(-326596608),110608913,720965278,843076928,27706190,1430895128,110608913,159649042,681411296,43948048,27706190,2120,42384236,26244963,717624549,65235125,30115742,615960324]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr44,fr45,fr6,fr18,fr7,fr19,fr20,fr54,fr55,fr56,fr58],[277,(-16295469675),115410158488,51832048632,325105592070,115410158488,2919432355,44222784634,49372352650,40633871042,12173609296,4755182275,587240,11740433372,7269854751,50438418591,92241920366,8342060534,96449219007]⟩,⟨[fr49,fr15,fr1,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr64,fr7,fr19,fr61,fr55,fr23,fr42,fr13,fr58],[4,(-116325023),3404748762,1163400930,940696102,3267481002,343190070,110824760,638596168,2725645184,175792192,8480,169536944,820210860,2007653910,100444135,120462968,104979852,940696102]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr64,fr18,fr7,fr19,fr20,fr61,fr65,fr23,fr42,fr66],[172,(-56230157663),50026239990,4345444864,210789950370,3061767028,420019816,27459635224,117202742912,7559064256,4345444864,364640,7290088592,4514133636,46964472962,149847203446,(-4371791923),5179907624,68947338674]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr64,fr18,fr7,fr20,fr61,fr65,fr55,fr39,fr70,fr12],[172,(-14484422376),50026239990,4345444864,141842611696,3061767028,420019816,27459635224,117202742912,7559064256,4345444864,364640,4514133636,46964472962,80899864772,68947338674,(-4371791923),5179907624,7290088592]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr2,fr3,fr43,fr64,fr18,fr7,fr19,fr20,fr61,fr65,fr55,fr62,fr41,fr71],[1032,(-103696076185),295564789398,18418251614,910760127222,5581885924,128016607008,721587059640,45354385536,18418251614,2187840,43740531552,27084801816,295564789398,485399188632,347856040942,1530883514,121765414041,31079445744]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr64,fr18,fr7,fr19,fr20,fr61,fr65,fr55,fr74,fr42],[172,(-13513570527),50026239990,4345444864,141842611696,3061767028,420019816,27459635224,117202742912,7559064256,4345444864,364640,7290088592,4514133636,46964472962,80899864772,68947338674,4371791923,5179907624]⟩,⟨[fr59,fr15,fr50,fr35,fr53,fr2,fr3,fr43,fr5,fr6,fr26,fr7,fr81,fr75,fr82,fr83,fr84,fr79,fr85],[1050,(-705598743117),267556388170,1573672751218,267556388170,26856977262,149755316196,698064435820,26355513932,46145450400,744840746,2226000,1368355101006,42190712200,44503447800,27557211150,405030842289,31621529100,477091501239]⟩,⟨[fr59,fr15,fr50,fr35,fr53,fr2,fr3,fr43,fr5,fr6,fr26,fr7,fr75,fr90,fr82,fr83,fr105,fr106,fr85],[219,(-12701521266),59743237215,241179691473,59743237215,5010805248,26508337302,60915985728,92540489544,9624622512,352283454,464280,8799777116,34462917221,9282147684,5747646897,26632502619,6595347498,34815837075]⟩,⟨[fr49,fr15,fr50,fr35,fr2,fr29,fr43,fr44,fr5,fr6,fr7,fr54,fr107,fr108,fr109,fr42,fr110,fr12,fr103],[6,(-98121032),5193864744,5379701776,166237140,957894252,513911016,167232852,1157069700,263688288,12720,2423924234,(-2736220794),9314810,2596932372,180694452,576581691,254305416,157469778]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr2,fr29,fr44,fr5,fr6,fr7,fr19,fr54,fr107,fr108,fr109,fr42,fr111,fr13],[6,(-109918391),513911016,5193864744,6236220136,166237140,957894252,681143868,129247668,263688288,12720,254305416,3109138922,(-2736220794),180618482,2596932372,180694452,576581691,157469778]⟩,⟨[fr49,fr15,fr1,fr50,fr52,fr35,fr112,fr2,fr29,fr44,fr6,fr7,fr20,fr54,fr107,fr109,fr70,fr39,fr12],[4,(-260070562),358072304,3448215644,56339300,4371237950,76776470,110824760,638596168,482817616,175792192,8480,104979852,2469345080,(-2263264738),1724107822,120462968,457574051,169536944]⟩,⟨[fr49,fr15,fr50,fr16,fr52,fr35,fr2,fr29,fr44,fr6,fr7,fr19,fr20,fr54,fr107,fr109,fr113,fr114,fr115],[8,(-448865511),7715162412,1637462248,10092084,8690855808,221649520,1277192336,965635232,351584384,16960,339073888,209959704,5552248252,(-4833308522),3857581206,240925936,966277943,357745470]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr53,fr2,fr29,fr43,fr64,fr18,fr7,fr19,fr20,fr107,fr109,fr113,fr114,fr116],[4,1989504483,1959213556,2434868732,2850644908,530529296,99351144,638596168,1448452848,175792192,11473616,8480,169536944,104979852,(-940696102),952169718,120462968,237145945,2281057530]⟩,⟨[fr49,fr15,fr50,fr35,fr2,fr3,fr29,fr44,fr6,fr18,fr7,fr54,fr107,fr108,fr109,fr117,fr118,fr12,fr103],[870,(-20427650888),748968303192,911020019848,21982577574,3055798134,135838868406,107050030236,38234801760,2121807726,1844400,435163689602,(-365077195386),38111726240,374484151596,26200695540,78325208571,36874285320,22833117810]⟩,⟨[fr49,fr15,fr1,fr50,fr16,fr35,fr2,fr29,fr44,fr6,fr7,fr19,fr54,fr107,fr109,fr119,fr120,fr13,fr121],[4,(-182061751),10092084,3852535164,808639040,4335335820,110824760,638596168,482817616,175792192,8480,169536944,2760986000,(-2409085198),1926267582,120462968,481877461,104979852,166257630]⟩,⟨[fr49,fr15,fr1,fr50,fr53,fr2,fr3,fr29,fr43,fr6,fr7,fr19,fr107,fr109,fr119,fr120,fr13,fr122,fr123],[12,4285540247,6864781404,7484086340,1312533152,332474280,99574592,1816213912,4544507728,527376576,25440,508610832,(-3085776594),3085776594,361388904,755385883,314939556,6403692110,8796568612]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr53,fr2,fr44,fr6,fr7,fr19,fr54,fr107,fr109,fr119,fr120,fr13,fr122,fr124],[12,2694035521,6862132772,6577303700,12431645068,3128747064,332474280,2725645184,527376576,25440,508610832,2728293816,(-4449923502),1724278318,361388904,982743701,314939556,4130113930,1915788504]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr2,fr29,fr6,fr7,fr19,fr54,fr107,fr109,fr119,fr120,fr13,fr122,fr99,fr30],[4,662869077,975727316,3369717548,3369700588,110824760,1362822592,175792192,8480,169536944,1312533152,(-1684858774),1684858774,120462968,361173057,104979852,1040786410,639813808,724226424]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr53,fr2,fr29,fr6,fr7,fr19,fr107,fr119,fr120,fr13,fr122,fr99,fr30,fr125],[6,3428510371,6518167296,2713450972,6969764801,2713450972,166237140,2044233888,263688288,12720,254305416,(-1542888297),180694452,634840991,157469778,5259030451,1757957765,1086339636,1542888297]⟩,⟨[fr49,fr15,fr1,fr50,fr53,fr2,fr29,fr44,fr6,fr7,fr19,fr107,fr108,fr109,fr119,fr120,fr13,fr122,fr126],[44,14916266889,4268981464,22290132274,9326234650,1219072360,7024557848,5310993776,1933714112,93280,1864906384,(-10357657358),478428410,6481948812,1325092648,2610272101,1154778372,22204395310,12628010320]⟩,⟨[fr49,fr15,fr50,fr35,fr53,fr2,fr3,fr29,fr43,fr64,fr7,fr19,fr107,fr109,fr119,fr120,fr13,fr122,fr127],[4,1531058861,2377500652,2873592140,496108448,110824760,91788928,546807240,1632030704,175792192,8480,169536944,(-940696102),940696102,120462968,237145945,104979852,2281057530,2464052660]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr2,fr29,fr44,fr6,fr7,fr19,fr54,fr107,fr109,fr119,fr120,fr13,fr122,fr128],[12,868933067,1647554332,10748966452,11388729380,332474280,1915788504,639813808,527376576,25440,508610832,5857040880,(-6014297034),5374483226,361388904,1243472623,314939556,1522824710,2425917120]⟩,⟨[fr49,fr15,fr52,fr35,fr2,fr44,fr64,fr7,fr20,fr129,fr130,fr108,fr93,fr24,fr131,fr12,fr25,fr30],[1110,(-39833873000),19539408560,938323684060,12672592932,191851252960,48782333280,2353200,29131908930,463972579475,311200143635,40328090560,1605574548910,33428473620,(-314361411255),47046501960,18081277968,148252566804]⟩,⟨[fr49,fr15,fr37,fr52,fr35,fr2,fr44,fr64,fr7,fr20,fr130,fr108,fr93,fr24,fr131,fr12,fr25,fr132],[810,(-1945923504524),1334264209440,1659051721830,3094015977298,15257807010,160033693620,35597918880,1717200,21258420030,222684043374,594388127000,(-1105834413194),24393751020,(-169296475725),34331231160,7184206890,2935385706666]⟩,⟨[fr49,fr15,fr44,fr64,fr18,fr7,fr20,fr133,fr107,fr129,fr108,fr93,fr24,fr131,fr12,fr25,fr128,fr123],[54,(-622896184),5111673919,2373194592,1017187134,114480,1417228002,15512119813,66685243448,19749016618,22794998201,67589288846,1626250068,(-13320805983),2288748744,478947126,16671716967,71592366770]⟩,⟨[fr49,fr15,fr44,fr64,fr7,fr20,fr107,fr108,fr93,fr24,fr131,fr12,fr25,fr99,fr134,fr135,fr136,fr137],[6,4445243208,2164948304,263688288,12720,157469778,15028804722,3857581206,17449372926,180694452,(-2384255895),254305416,166237140,8903925052,7675847184,3221595432,2034374268,4789823708]⟩,⟨[fr49,fr15,fr35,fr64,fr7,fr20,fr107,fr108,fr93,fr24,fr131,fr12,fr25,fr99,fr128,fr138,fr136,fr139],[6,(-671988248),3174943888,263688288,12720,157469778,15028804722,5136889070,12332141470,180694452,(-2384255895),254305416,166237140,11068873356,6494844912,3837923592,2034374268,1213048188]⟩,⟨[fr49,fr15,fr1,fr44,fr64,fr18,fr7,fr20,fr107,fr93,fr24,fr131,fr12,fr99,fr134,fr135,fr140,fr137],[2,3965395104,2139797426,241408808,87896096,55412380,4240,52489926,2349807334,5640310770,60231484,(-351452925),84768472,3448215644,5840787740,2848527234,319298084,2535803762]⟩,⟨[fr49,fr15,fr35,fr2,fr43,fr44,fr64,fr18,fr7,fr20,fr130,fr93,fr24,fr131,fr12,fr99,fr140,fr122],[430,248829774084,99268860292,1050049540,123117844680,10863612160,18897660640,10863612160,911600,11285334090,98521596466,596336047794,12949769060,(-73462279795),18225221480,659287800340,68649088060,348074005106]⟩,⟨[fr49,fr15,fr35,fr2,fr44,fr64,fr18,fr7,fr20,fr130,fr93,fr24,fr131,fr12,fr25,fr99,fr128,fr122],[3870,1942520748636,373762110918,23020614430,221500516990,170078945760,49877796840,8204400,101568006810,1183641586314,6554813302626,116547921540,(-908616533255),164026993320,34324544030,6917922797630,1629314724250,2934701233874]⟩,⟨[fr49,fr15,fr37,fr35,fr2,fr43,fr64,fr18,fr7,fr20,fr130,fr108,fr24,fr131,fr12,fr25,fr157,fr121],[9036,(-10729816323696),11313928994320,19978021850922,57029664277,5355794279816,397114561728,113179649479,19156320,237149485668,2755795375944,3818311623153,272125844712,(-2114955539268),382983956496,80143819084,11968833614358,16052436871914]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr49,fr15,fr43,fr64,fr18,fr7,fr20,fr133,fr130,fr93,fr24,fr131,fr12,fr25,fr99,fr157,fr122,fr123],[90,43890029628,53344564540,3955324320,1695311890,190800,2362046670,23020614430,28811420022,157577004678,2710416780,(-22201343305),3814581240,798245210,89667921370,5686537940,67392284902,29464231414]⟩,⟨[fr49,fr15,fr43,fr64,fr18,fr7,fr20,fr107,fr130,fr93,fr24,fr131,fr12,fr25,fr99,fr157,fr122,fr138],[18,9882625980,10668912908,791064864,339062378,38160,472409334,920516712,5578180662,32620020990,542083356,(-4440268661),762916248,159649042,22537707160,216790876,15135387062,3683606174]⟩,⟨[fr49,fr15,fr37,fr29,fr44,fr64,fr7,fr20,fr107,fr129,fr130,fr93,fr24,fr131,fr12,fr165,fr166,fr123],[18,(-353593344),571788504,2873682756,2172679272,791064864,38160,472409334,1701210268,7270454963,2957191939,23697453210,542083356,(-4659210585),762916248,1380332440,249355710,18754007216]⟩,⟨[fr49,fr15,fr29,fr44,fr64,fr7,fr20,fr107,fr93,fr24,fr131,fr12,fr30,fr165,fr166,fr99,fr134,fr135],[2,1160649118,414596168,177876752,87896096,4240,52489926,1446145761,3832987624,60231484,(-517690065),84768472,95298084,1346960613,27706190,2164787087,1799905901,1446154241]⟩,⟨[fr49,fr15,fr37,fr29,fr44,fr64,fr7,fr20,fr107,fr129,fr93,fr24,fr131,fr12,fr165,fr166,fr167,fr168],[6,(-117864448),2330533391,957894252,724226424,263688288,12720,157469778,2538531382,1269278411,7899151070,180694452,(-1553070195),254305416,4571509329,83118570,(-1634509432),(-2139937223)]⟩,⟨[fr49,fr15,fr1,fr29,fr44,fr64,fr7,fr20,fr129,fr130,fr108,fr93,fr24,fr131,fr12,fr170,fr137,fr123],[30,(-589322240),4743257328,4789471260,3621132120,1318441440,63600,787348890,15008772915,7039935939,693607484,39495755350,903472260,(-7765350975),1271527080,415592850,5696238168,47565327928]⟩,⟨[fr49,fr15,fr1,fr29,fr44,fr64,fr7,fr20,fr107,fr93,fr24,fr131,fr12,fr170,fr99,fr134,fr137,fr135],[2,4962817944,3802168826,319298084,241408808,87896096,4240,52489926,3347230174,7635156450,60231484,(-517690065),84768472,27706190,4002339444,7503159140,3865700882,3347238654]⟩,⟨[fr49,fr15,fr35,fr29,fr64,fr7,fr20,fr107,fr108,fr24,fr131,fr12,fr30,fr170,fr99,fr138,fr139,fr121],[4,(-5344677012),12393413817,1362822592,175792192,8480,104979852,6694460348,3817578225,120462968,(-1035380130),169536944,724226424,55412380,8487496504,3848397023,4204150527,7899151070]⟩,⟨[fr49,fr15,fr1,fr29,fr64,fr7,fr20,fr130,fr108,fr93,fr24,fr131,fr12,fr30,fr170,fr99,fr122,fr123],[30,8650888028,2668151280,10221169440,1318441440,63600,787348890,10041690522,1385309500,48735965618,903472260,(-7765350975),1271527080,5431698180,415592850,63656223780,13860315402,27009801344]⟩,⟨[fr49,fr15,fr1,fr29,fr64,fr7,fr20,fr107,fr130,fr93,fr24,fr131,fr12,fr30,fr170,fr99,fr122,fr172],[14,14656293684,9878988512,4769879072,615272672,29680,367429482,6694417948,3347238654,33362663226,421620388,(-3623830455),593379304,2534792484,193943330,29706237764,22396966094,8633851248]⟩,⟨[fr49,fr15,fr35,fr29,fr64,fr7,fr20,fr130,fr108,fr93,fr24,fr131,fr12,fr30,fr170,fr99,fr138,fr173],[30,(-589322240),38560064179,10221169440,1318441440,63600,787348890,10041690522,3695362067,39495755350,903472260,(-7765350975),1271527080,5431698180,415592850,63656223780,4262006421,6930157701]⟩,⟨[fr49,fr15,fr1,fr35,fr29,fr64,fr7,fr20,fr107,fr129,fr93,fr24,fr131,fr12,fr170,fr167,fr168,fr128],[6,(-117864448),3903347338,12467761458,957894252,263688288,12720,157469778,2538531382,7503159140,7899151070,180694452,(-1553070195),254305416,83118570,(-17281391804),3369717082,2172679272]⟩,⟨[fr49,fr15,fr37,fr52,fr2,fr29,fr44,fr64,fr7,fr20,fr129,fr130,fr108,fr93,fr24,fr131,fr12,fr176],[7778,(-431471222504),5128784917672,1273763709136,65947431448,1241750248676,938838854312,341827917344,16489360,204133322214,2070331430461,2691032640789,488281997196,12469369715050,234240241276,(-2431316077405),329664587608,149551314372]⟩,⟨[fr49,fr15,fr35,fr2,fr43,fr44,fr64,fr18,fr7,fr19,fr20,fr129,fr130,fr108,fr93,fr40,fr177,fr25],[7398,(-480475084397),7332400777300,67520549187,151917270060,1411001978376,325127659104,71834088171,15683760,313558577928,194160236274,3021250399878,1601999327784,337029702965,8539513380574,222796259316,(-1689909321297),65615756262]⟩,⟨[fr49,fr15,fr37,fr52,fr2,fr3,fr44,fr64,fr7,fr19,fr20,fr107,fr129,fr93,fr40,fr177,fr165,fr166],[978,(-56270141297),191209177933,301546231965,6819316800,156136763076,222140082496,42981190944,2073360,41451782808,25667573814,322856391266,161430268993,1105713176410,29453195676,(-219053857785),745156020627,10138668510]⟩,⟨[fr49,fr15,fr35,fr29,fr43,fr44,fr64,fr18,fr7,fr19,fr20,fr129,fr130,fr108,fr93,fr40,fr177,fr170],[330,(-23303951125),468071201216,52684183860,84936724632,11520211776,14502855840,2971575384,699600,13986797880,8660837790,143511442833,71058635793,13135324324,386908102706,9938194860,(-76504134573),3085733658]⟩,⟨[fr49,fr15,fr52,fr35,fr2,fr29,fr44,fr64,fr7,fr19,fr20,fr129,fr130,fr108,fr93,fr40,fr177,fr176],[2310,(-193803040115),133001565792,1282196229418,36400434822,368789287020,278827173240,101519990880,4897200,97907585160,60625864530,995672267205,521278292289,91274806214,2806517942110,69567364020,(-553934171355),27600864078]⟩,⟨[fr49,fr15,fr35,fr2,fr43,fr44,fr64,fr18,fr7,fr19,fr20,fr129,fr130,fr108,fr93,fr42,fr178,fr25],[7398,(-1279199368430),7332400777300,67520549187,151917270060,1411001978376,325127659104,71834088171,15683760,313558577928,194160236274,3021250399878,1601999327784,337029702965,8539513380574,222796259316,1689909321297,65615756262]⟩,⟨[fr49,fr15,fr52,fr2,fr3,fr43,fr64,fr7,fr19,fr20,fr107,fr129,fr130,fr93,fr42,fr178,fr165,fr166],[1654,(-104915403694),998252718736,23643017912,264059515468,1127054283584,72690071392,3506480,70103526344,43409168802,361201997252,168931380993,11673124113,1547052167310,49811437268,309914594195,1248539614248,11091510174]⟩,⟨[fr49,fr15,fr35,fr2,fr29,fr44,fr64,fr18,fr7,fr19,fr20,fr129,fr130,fr108,fr93,fr42,fr178,fr170],[3642,(-211169048194),4599730742792,14156120772,581441810964,439605439368,160058790816,65654745636,7721040,154363387512,95584155246,1622537865861,573259847277,159808693864,3366812215394,109681532364,674968767597,10547538786]⟩,⟨[fr49,fr15,fr52,fr35,fr2,fr29,fr44,fr64,fr7,fr19,fr20,fr129,fr130,fr108,fr93,fr42,fr178,fr176],[2310,(-469467755390),133001565792,1282196229418,36400434822,368789287020,278827173240,101519990880,4897200,97907585160,60625864530,995672267205,521278292289,91274806214,2806517942110,69567364020,553934171355,27600864078]⟩,⟨[fr49,fr15,fr50,fr35,fr2,fr3,fr43,fr44,fr18,fr7,fr19,fr20,fr107,fr108,fr109,fr179,fr180,fr117,fr181],[606,(-19538769802),444875940780,634884838810,13906772637,96747319452,135838868406,92365458990,2883178503,1284720,25684847016,15904447578,(-122203560612),63238896755,222437970390,(-212331789338),(-26632517088),18250139652,32542294194]⟩,⟨[fr49,fr15,fr1,fr50,fr35,fr2,fr3,fr29,fr44,fr7,fr20,fr107,fr108,fr109,fr179,fr180,fr117,fr182,fr12],[42,(-2022931198),4243615452,36098557872,44429026960,1163659980,323119170,6382140594,5284997748,89040,1102288446,(-18765802554),1522824710,18049278936,(-23868285806),(-1845818016),1264861164,3971448003,1780137912]⟩,⟨[fr49,fr15,fr52,fr35,fr44,fr18,fr7,fr19,fr20,fr107,fr108,fr179,fr180,fr117,fr184,fr25,fr99,fr138],[54,(-1348333169),4317269320,46205738648,10668912908,1017187134,114480,2288748744,1417228002,86434260066,32669506510,67589288846,(-2373194592),1626250068,13320805983,478947126,88950947296,25386628122]⟩,⟨[fr49,fr15,fr35,fr2,fr44,fr7,fr19,fr20,fr107,fr129,fr108,fr179,fr180,fr117,fr184,fr25,fr99,fr127],[54,(-670208413),55948006016,1017187134,10668912908,114480,2288748744,1417228002,63559101550,10668912908,23944426276,56739292750,(-2373194592),1626250068,11286431715,478947126,46275295664,21652500826]⟩,⟨[fr49,fr15,fr37,fr52,fr29,fr44,fr7,fr19,fr20,fr107,fr129,fr179,fr180,fr117,fr184,fr185,fr165,fr166],[18,(-522425031),6582972815,7645693743,2873682756,2172679272,38160,762916248,472409334,7615594146,2581953159,23697453210,(-791064864),542083356,4659210585,817254716,14123155345,249355710]⟩,⟨[fr49,fr15,fr35,fr29,fr44,fr7,fr19,fr20,fr107,fr129,fr108,fr179,fr180,fr117,fr184,fr30,fr170,fr186],[6,(-4644727225),13034999668,1243788504,533630256,12720,254305416,157469778,6992286897,3049403625,2785700951,5663858296,(-263688288),180694452,1553070195,285894252,83118570,3352939161]⟩,⟨[fr49,fr15,fr1,fr35,fr29,fr7,fr19,fr20,fr130,fr108,fr179,fr180,fr117,fr184,fr30,fr170,fr99,fr187],[30,17609712151,2668151280,27009801344,10221169440,63600,1271527080,787348890,10041690522,1385309500,48735965618,(-1318441440),903472260,7765350975,5431698180,415592850,63656223780,13860315402]⟩,⟨[fr49,fr15,fr1,fr35,fr29,fr7,fr19,fr20,fr107,fr129,fr179,fr180,fr117,fr184,fr170,fr167,fr168,fr128],[6,(-174141677),3903347338,12467761458,957894252,12720,254305416,157469778,2538531382,7503159140,7899151070,(-263688288),180694452,1553070195,83118570,(-17281391804),3369717082,2172679272]⟩,⟨[fr49,fr15,fr52,fr35,fr2,fr29,fr44,fr7,fr19,fr20,fr129,fr130,fr108,fr179,fr180,fr117,fr184,fr176],[2310,(-52378594405),133001565792,1282196229418,36400434822,368789287020,278827173240,4897200,97907585160,60625864530,995672267205,521278292289,91274806214,2806517942110,(-101519990880),69567364020,553934171355,27600864078]⟩,⟨[fr49,fr15,fr50,fr35,fr2,fr29,fr44,fr18,fr7,fr19,fr20,fr107,fr129,fr108,fr109,fr188,fr189,fr117,fr190],[24,(-666686193),18652095108,25595225092,557242170,3831577008,2896905696,107706390,50880,1017221664,629879112,(-7485960072),1018599378,1543095596,9326047554,(-9504364920),351584384,722777808,1560073017]⟩,⟨[fr49,fr15,fr50,fr35,fr2,fr3,fr43,fr44,fr18,fr7,fr129,fr130,fr108,fr109,fr188,fr189,fr117,fr12,fr103],[42,(-1318999416),23261410404,45600267356,782579412,6705259764,9538143996,6360376812,381080568,89040,3765192969,259538499,5870000482,11630705202,(-2071957118),615272672,1264861164,1780137912,1102288446]⟩]
private theorem frk10:FQ.allOk 18 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr49,fr15,fr1,fr35,fr2,fr3,fr29,fr44,fr64,fr7,fr19,fr20,fr129,fr130,fr108,fr188,fr117,fr191],[34,(-2825047471),31007211232,44056497252,942010460,2737680564,2690386864,5929070112,1494233632,72080,1441064024,892328742,14198636393,2888792553,1976356704,19641577130,1023935228,4090678805]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr2,fr3,fr43,fr18,fr7,fr19,fr20,fr129,fr130,fr108,fr109,fr192,fr193,fr117],[1482,(-104785193344),809891978292,292577333352,1551794613968,28976811426,236599880244,1009851540672,12083762154,3141840,62813437752,38895035166,26094055419,30510694905,228479853448,404945989146,29689815454,65131007136,44631529644]⟩,⟨[fr213,fr200,fr195,fr37,fr51,fr35,fr53,fr2,fr4,fr43,fr201,fr6,fr3,fr202,fr203,fr214,fr215,fr57],[1,(-1659848048),2679713650,2498807526,6387124605,4064366661,600516268,138442088,14691381263,18231964524,69220564,230261166,2120,337998729,21642852,4639568465,216536332,4002658401]⟩,⟨[fr213,fr200,fr1,fr50,fr216,fr35,fr53,fr2,fr4,fr43,fr201,fr6,fr3,fr202,fr203,fr214,fr217,fr215,fr218],[2,(-1701503899),1980004445,1027697305,6387124605,6510541125,7588157141,276884176,8831879158,15913045680,138441128,460522332,4240,675997458,43285704,6042752536,1618192197,433072664,6387124605]⟩,⟨[fr213,fr200,fr1,fr195,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr202,fr217,fr204,fr210,fr12,fr206,fr57],[4,(-3121288679),6262236540,2202688460,10918231212,553768352,34696090596,48858423640,1276061635,921044664,8480,1351994916,16257466644,469394449,866145328,86571408,999179379,6270974342]⟩,⟨[fr213,fr200,fr1,fr50,fr37,fr216,fr35,fr53,fr2,fr43,fr201,fr6,fr3,fr202,fr214,fr204,fr210,fr12,fr218],[20,(-6506765347),85464145272,13513357444,75373254004,73580399232,81287333220,79117955804,2768841760,70811665220,1384411280,4605223320,42400,6759974580,79845831724,14610372117,4330726640,432857040,73580399232]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr202,fr203,fr65,fr204,fr210,fr220],[4,(-10660381339),14531569640,2202688460,16257466644,10918231212,553768352,34696090596,48858423640,276882256,921044664,8480,1351994916,86571408,24526799744,469394449,866145328,11984851060]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr203,fr61,fr65,fr217,fr221,fr7],[2,(-1078283365),6796390371,1570738679,1197518894,3581537810,276884176,19225623094,26306789616,138441128,460522332,4240,43285704,1408183347,6270974342,5523031081,433072664,675997458]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr202,fr203,fr65,fr217,fr209,fr222],[4,(-2933613349),14531569640,2202688460,4272615584,10918231212,553768352,34696090596,48858423640,276882256,921044664,8480,1351994916,86571408,12541948684,11984851060,2129041535,866145328]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr202,fr203,fr61,fr65,fr217,fr205],[2,(-2567649227),6796390371,1570738679,1197518894,3581537810,276884176,19225623094,26306789616,138441128,460522332,4240,675997458,43285704,1408183347,6270974342,5523031081,433072664]⟩,⟨[fr213,fr200,fr1,fr195,fr37,fr53,fr2,fr43,fr201,fr219,fr3,fr202,fr203,fr61,fr65,fr217,fr223,fr210],[4,(-1199933065),55636583612,4338996252,43241321764,2373000044,553768352,14162333044,276882256,921044664,8480,1351994916,86571408,6408923376,12541948684,9848543268,598759447,866145328]⟩,⟨[fr213,fr200,fr195,fr17,fr53,fr2,fr236,fr5,fr201,fr219,fr3,fr75,fr90,fr237,fr238,fr233,fr234,fr99],[4,(-8492),3141477358,2664685902,9979442314,268992201,284776151,13592780742,276882256,921044664,8480,938788898,8269333100,1351994916,86571408,866145328,12541948684,32319757440]⟩,⟨[fr213,fr200,fr1,fr195,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr75,fr90,fr237,fr238,fr233,fr234,fr240],[2,(-4246),6796390371,1570738679,4989721157,276884176,9078712198,16159878720,138441128,460522332,4240,469394449,4134666550,675997458,43285704,433072664,6270974342,8128733322]⟩,⟨[fr213,fr200,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr6,fr3,fr214,fr244,fr245,fr246,fr210,fr247,fr7,fr242],[60,(-86532498916),271734104724,209320826396,16867701172,14559302828,8306525280,212434995660,4153233840,13815669960,127200,243737229076,(-222841064648),10499334760,226994298488,12992179920,45930983303,20279923740,1298571120]⟩,⟨[fr213,fr200,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr6,fr3,fr202,fr214,fr244,fr245,fr246,fr210,fr248,fr12],[60,(-21620162993),271734104724,209320826396,16867701172,14559302828,8306525280,212434995660,4153233840,13815669960,127200,20279923740,243737229076,(-222841064648),10499334760,226994298488,12992179920,45930983303,1298571120]⟩,⟨[fr213,fr200,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr6,fr3,fr203,fr214,fr244,fr245,fr246,fr221,fr207,fr7],[60,(-32348500950),271734104724,209320826396,16867701172,14559302828,8306525280,212434995660,4153233840,13815669960,127200,1298571120,243737229076,(-222841064648),10499334760,226994298488,12992179920,45930983303,20279923740]⟩,⟨[fr213,fr200,fr1,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr6,fr3,fr202,fr203,fr214,fr244,fr246,fr249,fr250],[20,(-2404666873),10499334760,88478167956,75373254004,6322522708,4153145292,2768841760,70811665220,1384411280,4605223320,42400,6759974580,432857040,79845831724,(-73580399232),74964810512,4330726640,14610372117]⟩,⟨[fr213,fr200,fr50,fr37,fr35,fr53,fr2,fr4,fr43,fr243,fr6,fr3,fr214,fr244,fr246,fr251,fr252,fr7,fr242],[20,(-7979306296),88478167956,64873919244,6322522708,4153145292,2768841760,10499334760,81310999980,1384411280,4605223320,42400,79845831724,(-73580399232),74964810512,4330726640,14610372117,6759974580,432857040]⟩,⟨[fr213,fr200,fr50,fr37,fr216,fr35,fr53,fr236,fr253,fr201,fr6,fr3,fr202,fr214,fr244,fr254,fr255,fr12,fr121],[28,(-94210066797),45822263740,66583442180,153262057420,248320083100,137668701444,3876378464,30461191460,1938175792,6447312648,59360,9463964412,273205544324,(-183723248880),6063017296,33906302623,605999856,134517816592]⟩,⟨[fr213,fr200,fr50,fr53,fr2,fr253,fr201,fr6,fr3,fr202,fr214,fr133,fr244,fr246,fr254,fr255,fr12,fr99,fr123],[60,(-101989677),190469604808,87424334936,8306525280,70811665220,4153233840,13815669960,127200,20279923740,239537495172,119656858672,(-220741197696),149929532476,12992179920,43831116351,1298571120,248086233780,213589325856]⟩,⟨[fr213,fr200,fr50,fr35,fr53,fr201,fr6,fr3,fr202,fr214,fr244,fr246,fr254,fr255,fr12,fr99,fr138,fr256,fr128],[20,(-33996559),87093756676,7706933988,5537556572,1384411280,4605223320,42400,6759974580,79845831724,(-73580399232),73580399232,4330726640,14610372117,432857040,146184919224,63489507964,2768841760,70811665220]⟩,⟨[fr213,fr200,fr1,fr50,fr35,fr53,fr43,fr243,fr6,fr3,fr202,fr214,fr244,fr254,fr255,fr12,fr99,fr256,fr257],[20,(-33996559),10090891268,13513357444,81287333220,79117955804,70811665220,1384411280,4605223320,42400,6759974580,79845831724,(-73580399232),4330726640,14610372117,432857040,75373254004,2768841760,74964810512]⟩,⟨[fr213,fr200,fr50,fr35,fr236,fr201,fr6,fr3,fr202,fr214,fr244,fr246,fr254,fr255,fr12,fr99,fr138,fr258,fr259],[2,(-972472056),9816886982,1324449056,3540583261,138441128,460522332,4240,675997458,9645850144,(-8188673409),8188673409,433072664,1599476126,43285704,13510980608,8010217768,3263699085,1384389143]⟩,⟨[fr213,fr200,fr1,fr50,fr53,fr236,fr43,fr253,fr201,fr6,fr3,fr202,fr244,fr246,fr254,fr255,fr12,fr99,fr260],[6,13962821584,10579400104,4486457682,15318353120,830652528,2564685582,5672502976,415323384,1381566996,12720,2027992374,(-10097245011),4424742035,1299217992,2386965842,129857112,51587453554,19961457931]⟩,⟨[fr213,fr200,fr1,fr50,fr53,fr236,fr243,fr6,fr3,fr202,fr244,fr246,fr254,fr255,fr12,fr122,fr99,fr258,fr261],[2,5668911588,3932321792,2713051166,4700262616,3540583261,138441128,460522332,4240,675997458,(-3365748337),2286624193,433072664,998582826,43285704,8277239673,19535692280,3263699085,1217565272]⟩,⟨[fr213,fr200,fr1,fr50,fr53,fr236,fr253,fr201,fr6,fr3,fr202,fr244,fr254,fr255,fr12,fr122,fr99,fr135,fr262],[12,33875387903,22868590596,2503329188,41866088204,1661305056,13054796340,830646768,2763133992,25440,4055984748,(-20194490022),2598435984,5963880631,259714224,49442507438,97074896308,7809801188,7139693682]⟩,⟨[fr213,fr200,fr53,fr253,fr201,fr219,fr3,fr202,fr133,fr244,fr246,fr234,fr254,fr255,fr12,fr122,fr99,fr127,fr256],[6,16655891453,18265913734,7081166522,415323384,1381566996,12720,2027992374,130233522,(-7788899409),707732887,3235124208,1299217992,2002241575,129857112,23808700601,55691036204,16734988376,830652528]⟩,⟨[fr213,fr200,fr53,fr236,fr201,fr219,fr3,fr202,fr133,fr244,fr246,fr234,fr254,fr255,fr12,fr122,fr99,fr127,fr258],[8,30469216213,19633773964,14162333044,553764512,1842089328,16960,2703989832,14335977740,(-3304032690),3304032690,18475831988,1732290656,1489461013,173142816,43546878338,78975492620,41196428560,13054796340]⟩,⟨[fr213,fr200,fr50,fr35,fr53,fr236,fr253,fr201,fr219,fr3,fr202,fr244,fr254,fr255,fr12,fr122,fr99,fr127,fr261],[12,34335910235,1582284524,10385623534,40945043540,1661305056,13054796340,830646768,2763133992,25440,4055984748,(-18812923026),2598435984,5503358299,259714224,49903029770,106517201650,37147977960,5758126686]⟩,⟨[fr213,fr200,fr50,fr53,fr236,fr253,fr201,fr6,fr3,fr202,fr244,fr246,fr254,fr255,fr12,fr122,fr99,fr127,fr262],[8,19329508107,4272153188,22704191344,1107536704,8703197560,553764512,1842089328,16960,2703989832,(-13462993348),3904900594,1732290656,3325103655,173142816,27755137500,69923131664,15245727064,854895194]⟩,⟨[fr213,fr200,fr1,fr2,fr4,fr43,fr243,fr219,fr3,fr202,fr133,fr244,fr246,fr234,fr254,fr255,fr12,fr270,fr260],[4,32414160325,59865762208,553768352,15508526284,29670859328,276882256,921044664,8480,1351994916,36618649816,13073314128,6560459836,38688576940,866145328,(-1709491239),86571408,19356891708,46315656624]⟩,⟨[fr213,fr200,fr195,fr35,fr43,fr253,fr243,fr219,fr3,fr203,fr129,fr130,fr271,fr234,fr205,fr272,fr7,fr256,fr132],[60,(-130222957354),196813795080,352171430528,37375064880,58353310260,4153233840,13815669960,127200,1298571120,323060463045,33651988299,18066692140,250470414896,12992179920,(-74845817355),20279923740,8306525280,193680099606]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr213,fr200,fr195,fr37,fr253,fr243,fr219,fr3,fr203,fr244,fr129,fr271,fr234,fr205,fr272,fr7,fr256,fr99,fr134],[12,7926716086,39362759016,2491670992,14162333044,830646768,2763133992,25440,259714224,96322689278,1941391630,36551458518,84065390536,2598435984,(-14969163471),4055984748,1661305056,253174474908,12220941414]⟩,⟨[fr213,fr200,fr195,fr37,fr236,fr253,fr201,fr219,fr3,fr203,fr244,fr129,fr234,fr205,fr272,fr7,fr273,fr99,fr132],[20,(-10787258954),65604598360,3691301760,2768841760,21757993900,1384411280,4605223320,42400,432857040,26700394188,88614685904,116110531796,4330726640,(-24948605785),6759974580,48458388088,34290315076,15629442956]⟩,⟨[fr213,fr200,fr195,fr236,fr253,fr201,fr219,fr3,fr203,fr244,fr129,fr271,fr234,fr205,fr272,fr7,fr258,fr99,fr134],[4,3057517194,13120919672,1661158880,3613338428,276882256,921044664,8480,86571408,31069366846,1685326790,11560901758,28437075344,866145328,(-4989721157),1351994916,1107390528,82176702900,4696564886]⟩,⟨[fr213,fr200,fr195,fr37,fr236,fr253,fr201,fr219,fr3,fr203,fr244,fr234,fr205,fr272,fr7,fr273,fr167,fr270,fr121],[4,(-73049200514),13120919672,89352946256,553768352,4351598780,276882256,921044664,8480,86571408,(-30105795524),(-47669642364),866145328,(-4989721157),1351994916,62860489160,(-64033685708),(-88614685904),109463511676]⟩,⟨[fr213,fr200,fr1,fr195,fr236,fr43,fr243,fr219,fr3,fr203,fr244,fr129,fr234,fr205,fr272,fr7,fr270,fr128,fr122],[12,32294355098,46243607032,39362759016,1661305056,26152088824,830646768,2763133992,25440,259714224,35403591748,62860489160,108433029548,2598435984,(-14969163471),4055984748,34572944980,13012300196,48772399932]⟩,⟨[fr213,fr200,fr195,fr216,fr35,fr2,fr253,fr201,fr219,fr3,fr203,fr244,fr271,fr234,fr205,fr272,fr7,fr274,fr99],[12,(-220578190),39362759016,6250519754,23572678301,1661305056,14162333044,830646768,2763133992,25440,259714224,98264080908,39558977902,75918096260,2598435984,(-14969163471),4055984748,4786418757,268218131177]⟩,⟨[fr213,fr200,fr1,fr195,fr236,fr243,fr219,fr3,fr203,fr133,fr244,fr271,fr234,fr205,fr272,fr7,fr258,fr262,fr126],[12,(-220578190),36982982655,39362759016,21243499566,830646768,2763133992,25440,259714224,221824803265,140751080040,60802477468,75918096260,2598435984,(-14969163471),4055984748,19582194510,42486999132,55769242199]⟩,⟨[fr213,fr200,fr195,fr37,fr35,fr253,fr243,fr219,fr3,fr202,fr203,fr129,fr130,fr271,fr234,fr208,fr279,fr256,fr99],[36,(-2220038931),118088277048,7475012976,48883765656,42486999132,2491940304,8289401976,76320,12167954244,779142672,84537873064,42050873932,13331686276,227754288780,7795307952,(-44907490413),4983915168,444668632028]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr236,fr43,fr243,fr219,fr3,fr202,fr203,fr244,fr129,fr234,fr208,fr279,fr258,fr273],[12,(-740012977),11670662052,39362759016,12141443260,13209170938,16068657256,830646768,2763133992,25440,4055984748,259714224,19146125104,60802477468,75918096260,2598435984,(-14969163471),11547865882,18315478336]⟩,⟨[fr213,fr200,fr195,fr35,fr236,fr253,fr243,fr219,fr3,fr202,fr203,fr129,fr130,fr271,fr234,fr208,fr279,fr258,fr99],[12,(-740012977),39362759016,18786259544,3737506488,11670662052,830646768,2763133992,25440,4055984748,259714224,32332076008,13186400980,3613338428,75918096260,2598435984,(-14969163471),2076201432,136595079380]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr236,fr243,fr219,fr3,fr202,fr203,fr244,fr129,fr234,fr208,fr279,fr167,fr270,fr128],[12,(-740012977),29986140388,39362759016,48772399932,1661305056,830646768,2763133992,25440,4055984748,259714224,19146125104,79117955804,75918096260,2598435984,(-14969163471),(-38877777752),18315478336,39164389020]⟩,⟨[fr213,fr200,fr1,fr195,fr236,fr243,fr219,fr3,fr202,fr203,fr133,fr244,fr129,fr130,fr234,fr208,fr279,fr258,fr126],[12,(-740012977),6581743921,39362759016,21243499566,830646768,2763133992,25440,4055984748,259714224,45647088799,830646768,51644738300,9157739168,75918096260,2598435984,(-14969163471),19582194510,25368003465]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr2,fr4,fr43,fr243,fr219,fr3,fr202,fr203,fr244,fr129,fr130,fr234,fr210,fr280],[12,(-5315432512),11670662052,39362759016,30456921596,1661305056,28528093132,71015092264,830646768,2763133992,25440,4055984748,259714224,830646768,51644738300,9157739168,75918096260,2598435984,14969163471]⟩,⟨[fr213,fr200,fr1,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr3,fr202,fr203,fr244,fr246,fr281,fr180,fr251,fr282],[20,(-16790892455),10499334760,88478167956,75373254004,6322522708,4153145292,2768841760,70811665220,1384411280,42400,6759974580,432857040,(-73580399232),74964810512,(-84451055044),(-4605223320),4330726640,14610372117]⟩,⟨[fr213,fr200,fr1,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr3,fr203,fr244,fr246,fr281,fr180,fr251,fr283,fr7],[20,(-8940494918),10499334760,88478167956,75373254004,6322522708,4153145292,2768841760,70811665220,1384411280,42400,432857040,(-73580399232),74964810512,(-84451055044),(-4605223320),4330726640,14610372117,6759974580]⟩,⟨[fr213,fr200,fr195,fr37,fr35,fr253,fr201,fr3,fr202,fr203,fr244,fr129,fr271,fr281,fr180,fr251,fr284,fr256,fr99],[12,(-453884513),39362759016,3322317760,15463941784,14162333044,830646768,25440,4055984748,259714224,85763041400,12501039508,33308458148,75918096260,(-2763133992),2598435984,14969163471,1661305056,210105236628]⟩,⟨[fr213,fr200,fr1,fr195,fr236,fr253,fr201,fr3,fr202,fr203,fr244,fr129,fr281,fr180,fr251,fr284,fr258,fr273,fr99],[12,(-453884513),5599940422,39362759016,13383387273,5240074862,830646768,25440,4055984748,259714224,19146125104,54731755838,75918096260,(-2763133992),2598435984,14969163471,11722082217,24386199966,29040747284]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr236,fr243,fr3,fr202,fr203,fr244,fr129,fr281,fr180,fr251,fr284,fr167,fr270,fr128],[12,(-453884513),29986140388,39362759016,48772399932,1661305056,830646768,25440,4055984748,259714224,19146125104,79117955804,75918096260,(-2763133992),2598435984,14969163471,(-38877777752),18315478336,39164389020]⟩,⟨[fr213,fr200,fr195,fr35,fr236,fr253,fr201,fr3,fr202,fr203,fr244,fr129,fr271,fr281,fr180,fr251,fr284,fr258,fr99],[12,(-453884513),39362759016,18786259544,4983476640,10840015284,830646768,25440,4055984748,259714224,79118405880,19145675028,29986140388,75918096260,(-2763133992),2598435984,14969163471,3322171584,190171330068]⟩,⟨[fr213,fr200,fr1,fr195,fr236,fr243,fr3,fr202,fr203,fr133,fr244,fr271,fr281,fr180,fr251,fr284,fr258,fr262,fr126],[12,(-453884513),36982982655,39362759016,21243499566,830646768,25440,4055984748,259714224,221824803265,140751080040,60802477468,75918096260,(-2763133992),2598435984,14969163471,19582194510,42486999132,55769242199]⟩,⟨[fr213,fr200,fr1,fr50,fr37,fr35,fr53,fr2,fr43,fr243,fr3,fr202,fr203,fr244,fr246,fr285,fr189,fr251,fr286],[20,(-8974491477),10499334760,88478167956,75373254004,6322522708,4153145292,2768841760,70811665220,1384411280,42400,6759974580,432857040,(-73580399232),74964810512,(-82915980604),1535074440,4330726640,14610372117]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr236,fr43,fr253,fr243,fr219,fr3,fr244,fr129,fr285,fr251,fr287,fr7,fr242],[32,(-2491121568),60850853794,47630795654,130059733152,57336561722,4430146816,21615950520,27607473400,2215058048,7368357312,67840,(-25392415352),115420279274,49550758768,6929162624,(-11249488395),10815959328,692571264]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr43,fr243,fr219,fr3,fr202,fr203,fr244,fr129,fr271,fr285,fr251,fr288],[16,(-10020259299),26420724370,41623837054,55089017640,10859841634,2215073408,56649332176,1107529024,3684178656,33920,5407979664,346285632,30930075832,67509173810,9940848936,72264550656,3464581312,14528963811]⟩,⟨[fr213,fr200,fr1,fr50,fr35,fr53,fr2,fr43,fr5,fr243,fr3,fr202,fr203,fr244,fr129,fr246,fr289,fr290,fr251],[14,(-1809904674),8878772704,13952628925,31188714390,9980248421,1938189232,48803546468,764619186,969087896,29680,4731982206,302999928,(-23978711782),33835995211,24947799678,836946846,3223656324,3031508648]⟩]
private theorem frk12:FQ.allOk 18 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr49,fr15,fr1,fr50,fr52,fr35,fr53,fr2,fr3,fr44,fr5,fr6,fr7,fr54,fr75,fr76,fr77,fr78,fr79,fr80],[68,(-4359962943),28005759860,16362715220,19407842972,87100422404,16362715220,1884020920,10856134856,9938504136,16520455720,2988467264,144160,23720559484,12514466588,2882128048,1784657484,2669801245,2047870456,7336586777]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr5,fr6,fr18,fr7,fr54,fr75,fr77,fr86,fr87,fr88,fr80],[1676,(-121151625910),453245233292,505882748240,1751103623400,453245233292,33947467252,267571794392,351687184216,790358147880,73656928448,12488107188,3553120,124829020180,231809293348,43986557988,79362102275,71035979536,50473983592,123348660263]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr5,fr6,fr18,fr7,fr54,fr75,fr77,fr86,fr87,fr88,fr89],[258,(-151418915632),65061429554,744840746,390849240424,65061429554,6403356274,41189452836,174248393244,1555721124,11338596384,744840746,546960,360706247510,10366860712,6771200454,116577459809,10935132888,7769861436,123348660263]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr5,fr64,fr26,fr7,fr75,fr90,fr76,fr91,fr92,fr93,fr80],[657,(-52349887458),182198029765,111385772208,657939243967,182198029765,14587168026,75963030162,118929117604,343221299084,28873867536,1205266268,1392840,63527922084,55104353741,27846443052,17242940691,19786042494,86247125091,27846443052]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr5,fr6,fr18,fr7,fr54,fr75,fr76,fr77,fr94,fr92,fr89],[258,(-89230485875),65061429554,744840746,390849240424,65061429554,6403356274,41189452836,174248393244,1555721124,11338596384,744840746,546960,360706247510,10366860712,10935132888,6771200454,105642326921,7769861436,123348660263]⟩,⟨[fr49,fr15,fr50,fr52,fr35,fr53,fr2,fr3,fr43,fr45,fr5,fr6,fr18,fr7,fr19,fr54,fr75,fr103,fr104,fr80],[484,(-23960557456),106568183227,179456590006,577513379144,106568183227,8865435490,77270136328,118177387440,56146581026,155479098798,21270855232,4544360470,1026080,20513970224,100905147156,87109749259,12702562092,14576019128,43728057384]⟩,⟨[fr147,fr15,fr148,fr149,fr7,fr20,fr133,fr150,fr151,fr24,fr131,fr12,fr25,fr134,fr128,fr135,fr152,fr127,fr136],[2,6625189344,4732539674,87896096,4240,52489926,3689624452,5009601574,10959899250,60231484,(-794751965),84768472,55412380,10273778140,2164948304,3813542702,4732539674,7547205658,678124756]⟩,⟨[fr147,fr15,fr148,fr149,fr18,fr7,fr20,fr133,fr150,fr151,fr24,fr131,fr12,fr99,fr134,fr128,fr152,fr127,fr140],[2,3965395104,2294394954,87896096,55412380,4240,52489926,2848527234,2349807334,5640310770,60231484,(-351452925),84768472,841097218,5840787740,724226424,2294394954,4988324660,319298084]⟩,⟨[fr147,fr15,fr37,fr35,fr153,fr6,fr18,fr7,fr20,fr154,fr150,fr155,fr24,fr131,fr12,fr25,fr128,fr156,fr121],[54,(-99600538960),99619860204,169927792118,89219414310,2373194592,1017187134,114480,1417228002,29015159338,86434260066,57413917204,1626250068,(-13320805983),2288748744,478947126,32006738724,89219414310,148466464164]⟩,⟨[fr147,fr15,fr43,fr148,fr149,fr18,fr7,fr20,fr150,fr151,fr24,fr131,fr12,fr25,fr99,fr122,fr135,fr158,fr127],[18,43351709952,10668912908,27674112434,791064864,339062378,38160,472409334,28811420022,66089104962,542083356,(-4440268661),762916248,159649042,22537707160,65339013020,39047264634,27674112434,24207297136]⟩,⟨[fr147,fr15,fr37,fr35,fr43,fr153,fr149,fr18,fr7,fr20,fr159,fr155,fr151,fr24,fr131,fr12,fr25,fr99,fr160],[270,(-3114480920),170150270643,187811563207,160033693620,118148041173,11865972960,5085935670,572400,7086140010,86434260066,33696142451,337946444230,8131250340,(-66604029915),11443743720,2394735630,167915336757,118148041173]⟩,⟨[fr147,fr15,fr1,fr35,fr29,fr148,fr149,fr7,fr20,fr159,fr151,fr24,fr131,fr12,fr30,fr170,fr99,fr122,fr171],[10,4730708676,2274693260,6694417948,3407056480,1385309500,439480480,21200,262449630,3347230174,18092401206,301157420,(-2588450325),423842360,1810566060,138530950,21218741260,7390724134,1385309500]⟩,⟨[fr213,fr200,fr195,fr216,fr35,fr53,fr2,fr4,fr43,fr201,fr6,fr3,fr214,fr75,fr90,fr224,fr225,fr226,fr227,fr228],[8,(-11814149805),6282954716,27185561484,32514933288,19958884628,1107536704,25656105184,53980771272,553764512,1842089328,16960,27445136272,10939431624,3744330348,2703989832,173142816,3919257723,1732290656,6796390371]⟩,⟨[fr213,fr200,fr195,fr35,fr53,fr2,fr4,fr43,fr201,fr6,fr3,fr214,fr75,fr90,fr224,fr225,fr226,fr227,fr89],[4,(-2508879717),3141477358,16257466644,9979442314,553768352,12828052592,26990385636,276882256,921044664,8480,13722568136,938788898,10934019002,1351994916,86571408,5357824047,866145328,6796390371]⟩,⟨[fr213,fr200,fr1,fr195,fr216,fr35,fr53,fr2,fr43,fr5,fr201,fr6,fr3,fr75,fr90,fr225,fr229,fr230,fr231,fr228],[24,(-6423192906),39378673320,18848864148,40388980044,95755768776,59876653884,3322610112,83184967176,1789031088,1661293536,5526267984,50880,19095726736,78056800636,519428448,9577816563,8111969496,5196871968,10097245011]⟩,⟨[fr213,fr200,fr1,fr195,fr37,fr35,fr53,fr2,fr43,fr201,fr6,fr3,fr214,fr75,fr225,fr229,fr230,fr231,fr89],[2,(-7750043442),11881035797,1570738679,17348045298,8128733322,4989721157,276884176,7081166522,138441128,460522332,4240,17795303070,469394449,43285704,6088414232,675997458,433072664,6131699936]⟩,⟨[fr213,fr200,fr1,fr195,fr216,fr35,fr53,fr2,fr43,fr5,fr201,fr219,fr3,fr75,fr90,fr224,fr232,fr233,fr234,fr228],[6,(-5824275636),10506426835,4712216037,8111969496,22615425184,14969163471,830652528,19472724784,1770774782,415323384,1381566996,12720,4112173179,21499475674,2027992374,129857112,1299217992,2588984034,2027992374]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr43,fr5,fr201,fr6,fr3,fr75,fr90,fr224,fr225,fr235,fr233,fr89],[4,(-488624181),6563112220,3141477358,15959294796,9979442314,553768352,13864161196,298171848,276882256,921044664,8480,938788898,17497131222,1351994916,86571408,1927182013,866145328,3365748337]⟩,⟨[fr213,fr200,fr1,fr195,fr216,fr35,fr53,fr2,fr4,fr43,fr201,fr6,fr3,fr202,fr203,fr214,fr75,fr90,fr241,fr228],[2,(-1600460404),1599518403,1570738679,5196871968,8128733322,4989721157,276884176,3214989490,10296156012,138441128,460522332,4240,675997458,43285704,3662247262,2201685105,3601946592,433072664,1299217992]⟩,⟨[fr213,fr200,fr1,fr195,fr35,fr53,fr2,fr4,fr43,fr201,fr219,fr3,fr75,fr90,fr242,fr224,fr220,fr241,fr89],[2,(-780751430),2845959471,1570738679,8128733322,4989721157,276884176,722107354,7803273876,138441128,460522332,4240,469394449,8312968972,43285704,675997458,1629887458,433072664,1975215450]⟩]
private theorem frk13:FQ.allOk 19 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG64y60p2:Rules53 .g 64 ⟨1928790603,1928790603,-1844812226,481256330,1042584353,-1523836443,-361173057,0,43948048,0,27706190,159649042,-514296099,2120,42384236,26244963,30115742⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.pay.floor
  have I:=h.q.hL
  have J:=h.q.hX
  have K:=h.cz
  have M:=h.q.hv.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk6 0 ζ h.q.hi B A un ue D K ezr erz kwz t l x y
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ζ lev M re B D F K I J ezr erz az ar t y s01
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ζ lev A ue D F rb K I J ez ezr erz ar t y s01
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ζ lev M B ut D K I J ezr erz az ar t y s0 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ζ lev re A ue D rb K I J ez ezr erz ar t y s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ζ lev M re B ut D K I J ez ezr erz az t y s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ζ lev h.q.hi re A un D K I J ez ezr erz ar t y s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ζ lev h.q.he.2 A ut D rb K I J ez ezr erz ar t y s03
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ζ lev M h.q.hv.2 h.q.hr ut D F rb K I J ezr erz az t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ζ lev re B ut ue D F K I J ezr erz az ar t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ζ lev h.q.he.2 B A uv av uk D F K I J kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.hL
  have J:=h.q.ha
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  have Q:=h.so
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 0 ζ lev M h.q.hv.2 h.q.hK J F Q A uv h.q.hc B N I K hg her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 1 ζ lev M J F Q D A av uk h.q.hc B N I K hg her y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ζ lev M h.q.hv.2 F D A uv cm N I ef her lf t y x s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 2 ζ lev h.q.hi M J F Q D A uv cm N I ef her t y x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ζ lev M J F Q D A uv cm B N I K ef gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 4 ζ lev M J F Q D A uv cm B N K ef gr her z2 y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 5 ζ lev M J F D A uv cm B N I K ef gr her lf z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 11 ζ lev M F D A uv ue cm N I K ef gr her lf t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 6 ζ lev M J F Q D A uv cm B N I K ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.pay.floor
  have I:=h.q.hc
  have J:=h.b0
  have K:=h.so
  have N:=h.cz
  have Q:=h.q.ha
  have R:=h.q.hi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=R;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 0 ζ lev R J Q D K B A av ue I N hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 7 ζ lev J D K B A uv ue I rb N hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 1 ζ lev J Q D K B A uv ue I F N hg hs xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 2 ζ lev J Q D K B A uv ue I F N hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 3 ζ lev J Q D K B A uv ue cm rb N hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 4 ζ lev J Q D K B A uv ue I F N hg hs lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·rcases step53 w (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 12 ζ lev R J re K B A ue cm N hk l x y g s0 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 13 ζ lev J h.q.hv.1 D re K B ut ue cm N hs l x y g s1
    ·have s06:1≤e:=by have:=R;omega
     have s07:=hv s0
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 14 ζ lev R J D K B ut uv cm N hs rv l x y g s07
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 5 ζ lev J Q D K B A uv uk ue I F N h.q.hL hg hs hX y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 8 ζ lev J D K B A uv ue I rb N hs rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.q.he.2
  have D:=h.q.hX
  have F:=h.pay.floor
  have I:=h.cz
  have J:=h.q.hL
  have K:=h.q.hi
  have M:=h.pay.pole.1
  have N:=h.q.ha
  have Q:=h.b0
  have R:=h.q.hv.2
  have S:=h.q.hc
  have U:=h.q.hp
  have V:=h.mains60
  have W:=h.vCases
  have y0:=h.so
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 9 ζ lev Q B A ut uv av ue S I hg high.eq lm la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 10 ζ lev K Q B A ut av ue S I J hg high.eq lm la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 11 ζ lev K Q N B h.q.hs A ut av S I D hg high.eq la y t l
   ·rcases splitGap53 U (by decide) (28) with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 12 ζ lev Q h.q.hv.1 N B A ut av S I J D hg high.eq la y t s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 13 ζ lev K Q B y0 A ut uv cm F I J D high.eq la y t s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 14 ζ lev Q B A M ut av S F I hg high.eq lm la y t l x
   ·rcases splitGap53 U (by decide) (21) with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 15 ζ lev K Q h.q.hv.1 B A ut av S I J hg high.eq la y t x s0
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 16 ζ lev K Q y0 A M ut uv S I J high.eq la y t x s0 s3
       ·rcases V high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 17 ζ lev K Q B y0 A av S I J hg high.eq la y t x s0 s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 18 ζ lev K Q B A ut S I J hg high.eq la y t x s0 s1 s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 19 ζ lev K Q B y0 A ut S I J high.eq y t x s0 s1 s4 s42
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 20 ζ lev K Q y0 A ut av S I J high.eq lm la y t x s0 s42
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 20 ζ lev K Q y0 A ut av S I J high.eq lm la y t x s0 s42
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 21 ζ lev Q B y0 A M ut uv cm I J high.eq la y t x s0 s2
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 22 ζ lev K Q B A ut av S I J hg high.eq la y t x s0 s15
   ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 23 ζ lev N B A av cm I D high.w2 high.w5 lm g y t l s01 s1
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 24 ζ lev R N B A av cm I D high.w5 lm g y t l s01 s2
      ·rcases h.uCases with s3|⟨s30,s31,s32,s33,s34⟩
       ·rcases step53 e 0 with s4|s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 25 ζ lev av cm F I D ie high.eq high.w2 lm g y t l s01 s3 s4
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with s5|s5
         ·rcases step53 i 0 with s6|s6
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·rcases step53 a (0) with s8|s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 26 ζ lev av cm I D high.eq lm g y t l s01 s11 s2 s4 s7 s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 27 ζ lev B cm I D high.eq lm g y t l s01 s11 s3 s6 s7 s8
           ·rcases step53 a (0) with s8|s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 28 ζ lev K av cm F I D high.eq g y t l s11 s2 s4 s7 s8
            ·rcases splitGap53 U (by decide) (21) with s9|s9
             ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 0 lev B lm g s6 s8 s9
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 29 ζ lev B A uv av cm F I D high.w5 g y t l s11 s7 s9
          ·rcases splitGap53 h.modT (by decide) (5) with s7|s7
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 6 ζ lev ay cm I D ie high.eq g y t l s01 s2 s3 s4 s5 s6 s7
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 7 ζ lev ay cm F I D ie high.eq g y t l s11 s2 s3 s5 s6 s7
         ·rcases splitGap53 U (by decide) (21) with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 8 ζ lev R B ya S F I D hg high.eq lm y t l s01 s3 s5 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 30 ζ lev B A av cm F I D high.w5 g y t l s01 s11 s3 s6
       ·rcases splitGap53 U (by decide) (21) with s4|s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 31 ζ lev R B A uv cm F I D high.w5 lm y t l s01 s32 s4
        ·rcases step53 e 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 0 ζ lev uv cm F I D ie high.w5 g y t l s01 s11 s32 s4 s5
         ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (2) with s6|s6
          ·rcases step53 i 0 with s7|s7
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 1 ζ lev uv cm F I D high.eq high.w5 g y t l s01 s11 s32 s4 s7
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 9 ζ lev uv ay cm F I D high.eq g y t l s01 s11 s4 s5 s6 s7
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 10 ζ lev R B uv ya cm F I D high.w5 lm g y t l s01 s11 s6
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 U (by decide) (20) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 1 lev N B high.eq g s01 s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 2 ζ lev R ut av cm I D high.eq high.w2 high.w5 g y t l s02 s03 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 3 ζ lev ut av cm I D high.eq g y t l s0 s02 s03 s1 s2 s3
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 4 ζ lev R ut av cm I D high.eq high.w2 g y t l s02 s03 s1 s11
    ·rcases W with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases splitGap53 U (by decide) (20) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 2 lev N B lm g s2 s3
       ·rcases step53 a (0) with s4|s4
        ·rcases step53 e 0 with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 5 ζ lev K ut av cm I D high.w2 high.w5 lm g y t l s03 s4 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 6 ζ lev K ut av cm I D high.eq g y t l s03 s1 s3 s4 s5
        ·rcases splitGap53 U (by decide) (21) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 7 ζ lev B ut cm I D high.eq lm y t l s0 s03 s1 s2 s4 s5
         ·rcases step53 e 0 with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 8 ζ lev K ut cm I D high.w5 lm g y t l s0 s03 s1 s5 s6
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with s7|s7
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 11 ζ lev K B ut ay cm I D high.w5 g y t l s0 s03 s1 s5 s7
           ·rcases step53 a (4) with s8|s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 9 ζ lev K ut cm I D high.eq high.w5 g y t l s0 s03 s1 s5 s8
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 10 ζ lev B ut cm I D high.w5 lm g y t l s0 s03 s1 s2 s8
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 B s01 s1 s2
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 11 ζ lev K B ut cm I D high.eq high.w2 g y t l s03 s1 s11 s15
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 12 ζ lev R N A ut av cm I D high.w2 high.w5 lm g y t l s03
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 12 ζ lev R N A ut av cm I D high.w2 high.w5 lm g y t l s03
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 13 ζ lev B A uv av cm F I J D high.w2 high.w5 lm g y7 eq7 s01
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 14 ζ lev R N A M av cm I J D high.eq high.w2 g y7 eq7 s02 s03
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 15 ζ lev B ut uv av cm F I J D high.w2 high.w5 lm g y7 eq7 s03
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 16 ζ lev N B A ut av cm I J D high.w2 high.w5 lm g y7 eq7 s03
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 16 ζ lev N B A ut av cm I J D high.w2 high.w5 lm g y7 eq7 s03
    ·rcases V high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 17 ζ lev B A uv av cm F I J D high.w2 high.w5 lm g y ge8 s01
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 18 ζ lev N A M uv cm I J D high.eq high.w2 high.w5 g y ge8 s02 s03
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 19 ζ lev B A ut av cm F I J D high.w2 high.w5 lm g y ge8 s03
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 20 ζ lev N B A ut av cm I J D high.w2 high.w5 lm g y ge8 s03
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 20 ζ lev N B A ut av cm I J D high.w2 high.w5 lm g y ge8 s03
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 21 ζ lev Q B A M uv av F I J D high.eq lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 22 ζ lev K Q B A M ut av I D high.eq lm la g cg y s0 s02
   ·rcases V high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s1 s2
     ·rcases step53 i 0 with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 23 ζ lev N B av F I J D high.eq lm g cg y s0 s11 s21 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 24 ζ lev B A av I J D high.eq high.w2 lm g cg y s0 s11 s21 s3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 25 ζ lev R N ut av I J D high.eq high.w2 g cg y s0 s11 s12 s13
    ·rcases W with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·rcases splitGap53 U (by decide) (42) with s3|s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 26 ζ lev B ut av I J D high.eq high.w2 lm g cg y s0 s1 s13 s3
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 27 ζ lev K B ut I J D high.w5 lm g cg y s0 s1 s13 s2 s3
     ·have s26:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 28 ζ lev K B ut I J D high.eq high.w2 g cg y s0 s13 s2 s21 s25
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 29 ζ lev N B A ut av I J D high.w2 high.w5 lm g cg y s0 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 29 ζ lev N B A ut av I J D high.w2 high.w5 lm g cg y s0 s13
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 30 ζ lev Q B A ut av F I J D high.eq high.w2 lm la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 31 ζ lev Q B A M uv av F I high.w2 high.w5 lm la g cg y s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ lev K B A M ut av cm I J D high.w2 high.w5 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ lev Q N B A M uv F I J D high.w2 high.w5 lm la g cg y
theorem rG64y60p3:Rules53 .g 64 ⟨12372237934,9092008016,-23132837122,4989721157,6601094385,-6200375407,-3198952252,69220564,230261166,2136008746,0,960,-3365748337,2120,337998729,21642852,216536332⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.oddLimit
  have D:=h.q.he.1
  have F:=h.q.hc
  have I:=h.q.hL
  have J:=h.q.hX
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 0 ζ h.q.hi h.bi D A un yn F h.cz ezr erz kz l x y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 15 ζ lev h.q.hi h.bi D A un yn F h.cz I J ezr erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 16 ζ lev h.bi h.q.hv.2 D A un uv yn F h.cz I J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 17 ζ lev h.bi h.q.hv.2 D A un uv yn F h.cz I J erz t y B
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 18 ζ lev h.q.hi h.bi h.q.he.2 A yn F h.cz I J ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hi
  have I:=h.q.hX
  have J:=h.so
  have K:=h.cz
  have M:=h.bi
  have N:=h.q.hv.2
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ lev M N h.q.hK B J A un uv yn h.q.hc K D I hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ lev F h.b0 h.q.ha B J A un uv yn h.q.hc K D I hg her y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ lev F M J A un uv yn cm K D her t y x h.oddLimit s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ lev F h.b0 N h.q.ha B J A uv yn h.q.hc K D hg t y x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ lev F M B J A un uv yn cm K D I gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk3 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ lev F M B J A un uv yn cm K I ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ lev F M B J A un uv yn cm K D I gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ lev F M B J A un uv yn cm K D I ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 10 ζ lev F M N J A uv yn cm K D I ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hc
  have N:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  norm_num[Level53] at lev
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 12 ζ lev F N B I A un uv yn K J hg hs rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 13 ζ lev F B I A un uv yn K J hg hs rv lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 14 ζ lev D F N B I A uv ue yn K J hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 15 ζ lev D F h.q.hv.2 B I A uv yn K J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 16 ζ lev D F N B I A uv ue yn cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 17 ζ lev D F B I A uv ue yn K J hs rv lmu xmu t y s0
   ·rcases h.vCases with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 11 ζ lev F re I A ut ue yn cm J hs rv l x y g s0
    ·have s06:1≤e:=by have:=D;omega
     have s07:=hv s0
     rcases splitGap53 h.q.hp (by decide) (0) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 B s07 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 12 ζ lev D F I A un uv yn cm J hs rv l x y g s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 18 ζ lev D F N B I A un uv yn K J h.q.hL h.q.hX hg hs rv y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk13 19 ζ lev D F B I A un uv yn cm J hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.q.he.2
  have B:=h.q.hL
  have D:=h.q.hi
  have F:=h.q.hX
  have I:=h.pay.pole.1
  have J:=h.cz
  have K:=h.q.hv.2
  have M:=h.q.hc
  have N:=h.so
  have Q:=h.bi
  have R:=h.b0
  have S:=h.vCases
  have U:=h.mains60
  have V:=h.q.hp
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 13 ζ lev R K A N I uv ay M J hg high.eq hw la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 14 ζ lev R K A N I uv ay M J B hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 15 ζ lev R K A N I uv ay M J F hg high.eq hw la y t l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 16 ζ lev D R K A N I uv ay M J B F hg high.eq la y t
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 17 ζ lev R K A N I un uv ay M J hg high.eq la y t l x
   ·rcases splitGap53 V (by decide) (21) with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 18 ζ lev R K h.q.ha A N ut av yn M J B hg high.eq y t x s0
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases step53 i 0 with s2|s2
      ·rcases step53 e 0 with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 19 ζ lev R N I av yn M J B hg ie high.eq la y t x s1 s3
       ·rcases U high with ⟨s4,s41⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43⟩|⟨s4,s41,s42,s43,s44⟩|⟨s4,s41,s42,s43,s44⟩
        ·rcases h.uCases with s5|⟨s50,s51,s52,s53,s54⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 20 ζ lev R A N yn M J B hg high.eq la y t x s1 s2 s4 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 21 ζ lev D R A N uv ay M J B hg high.eq y t x s1 s4 s52
        ·rcases splitGap53 V (by decide) (22) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 22 ζ lev R A ut yn M J B hg high.eq la y t x s1 s2 s4 s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 23 ζ lev D R N ut uv av yn M J B high.eq la y t x s1 s5
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 24 ζ lev D R N ut ay M J B high.eq la y t x s0 s1 s4 s42
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 25 ζ lev D R N ut av yn M J B high.eq y t x s0 s1 s3 s41
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 25 ζ lev D R N ut av yn M J B high.eq y t x s0 s1 s3 s41
      ·rcases U high with ⟨s3,s31⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33⟩|⟨s3,s31,s32,s33,s34⟩|⟨s3,s31,s32,s33,s34⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 26 ζ lev N av yn cm J B ie high.eq la g y t x s0 s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 27 ζ lev N ut yn cm J B ie high.eq la g y t x s0 s1 s2 s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 28 ζ lev R A N ut av yn cm J B high.eq y t x s0 s1 s2 s32
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 29 ζ lev R N ut av yn M J B high.eq la y t x s0 s1 s2 s31
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 29 ζ lev R N ut av yn M J B high.eq la y t x s0 s1 s2 s31
     ·have s16:1≤e:=by have:=D;omega
      rcases splitGap53 V (by decide) (22) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk5 0 lev A hg high.eq t s11 s13 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 30 ζ lev D I un uv ay cm J B ie high.eq la g y t x s11 s2
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s1
     ·rcases splitGap53 V (by decide) (20) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 31 ζ lev Q A uv av ay cm J F high.w2 high.w5 lm g y t l s0 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 0 ζ lev Q K av ay cm J F high.eq high.w2 lm g y t l s0 s11 s2
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·rcases splitGap53 V (by decide) (20) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 1 ζ lev Q K ut av yn cm J F high.eq high.w2 g y t l s02 s1 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 2 ζ lev Q ut av yn cm J F high.eq high.w2 lm g y t l s0 s1 s2
     ·have s16:1≤e:=by have:=D;omega
      rcases splitGap53 V (by decide) (21) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 3 ζ lev Q K ut av yn cm J F high.eq g y t l s02 s1 s11 s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 4 ζ lev D Q ut uv ay cm J F high.eq high.w2 g y t l s11 s15 s2
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 5 ζ lev Q h.q.ha A I av yn cm J F high.eq lm g y t l s01 s1
     ·have s16:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f6 frk4 3 D A high.w2 s02 s1 s11
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ lev D Q ut ay cm J F ie high.eq lm g y t l s0 s01 s02
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 6 ζ lev D Q ut ay cm J F ie high.eq lm g y t l s0 s01 s02
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 7 ζ lev Q K A av ay cm J B F high.w2 high.w5 lm g y7 eq7 s0 s11
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 8 ζ lev D Q A ut uv ay cm J B F high.eq high.w2 g y7 eq7 s0 s02
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 9 ζ lev Q A ut av ay cm J B F high.w2 high.w5 lm g y7 eq7 s0 s1
      ·have s16:1≤e:=by have:=D;omega
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 10 ζ lev D Q A ut ay cm J B F high.eq high.w2 g y7 eq7 s1 s11 s15
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ lev D Q ut ay cm J B F ie high.eq high.w2 high.w5 g y7 eq7 s0 s02
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 11 ζ lev D Q ut ay cm J B F ie high.eq high.w2 high.w5 g y7 eq7 s0 s02
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 12 ζ lev D Q A I un uv ay cm J B F high.eq high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases top with s0|⟨s0,s02⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 13 ζ lev D R K A N I uv ay J B F high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 14 ζ lev D R K A N I uv ay J F high.eq la g cg y s0 s02
   ·rcases U high with ⟨s1,s11⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13⟩|⟨s1,s11,s12,s13,s14⟩|⟨s1,s11,s12,s13,s14⟩
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s1 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 15 ζ lev Q K A av yn J B F high.eq high.w2 lm g cg y s0 s1 s21
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 16 ζ lev D Q ut av yn J B F high.eq high.w2 g cg y s0 s1 s12 s2
     ·have s26:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ lev D Q A ut ay J B F high.eq high.w2 g cg y s0 s2 s21 s25
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 18 ζ lev Q A ut av yn J B F high.eq high.w2 lm g cg y s0 s1 s2
     ·have s26:1≤e:=by have:=D;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 17 ζ lev D Q A ut ay J B F high.eq high.w2 g cg y s0 s2 s21 s25
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 19 ζ lev D Q ut ay J B F ie high.eq lm g cg y s0 s1 s11 s12
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 19 ζ lev D Q ut ay J B F ie high.eq lm g cg y s0 s1 s11 s12
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases top with s0|⟨s0,s02,s03⟩|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 20 ζ lev D R K A N I uv ay J B F high.eq la g cg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 21 ζ lev D Q A N ut uv av ay cm J high.eq high.w2 g y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 22 ζ lev D Q A N I uv ay cm J B F high.eq high.w2 lm g y s0
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk12 23 ζ lev D R A N I uv ue ay J B F high.eq high.w2 la g cg y
private theorem yz64_psi {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .psi) H t z L xT yW):
  (t=0 → 0≤yW) ∧
  (4*t=H → -3*H≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → 4*H+24*(t)≤yW):=by
 simp only[Zero,TSpec62,psiSpec] at w
 omega
private theorem yf64_psi {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .psi).low*H+(TSpec62 .psi).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H+4*(t)≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,psiSpec] at w
 omega
private theorem yn64_psi {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .psi) G H a r w i L xT yW):
  (G=H → 6*H-12*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-2*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,psiSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym64_psi {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .psi) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → -4*H≤yW) ∧
  (4*t=4*H → -2*H≤yW) ∧
  (4*t=5*H → 0≤yW) ∧
  (4*t=6*H → -3*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,psiSpec] at w
 omega
private theorem yz64_aux {H t z L xT yW:ℤ} (hh:16≤H) (zn:0≤z)
 (w:Zero (TSpec62 .aux) H t z L xT yW):
  (t=0 → -6*z≤yW) ∧
  (4*t=H → -4*H-2*z≤yW) ∧
  (2*H≤4*t → -6*H≤yW) ∧
  (4*t≤ -H → -2*H+8*(t)-2*z≤yW):=by
 simp only[Zero,TSpec62,auxSpec] at w
 omega
private theorem yf64_aux {H t yW:ℤ} (hh:16≤H)
 (w:(TSpec62 .aux).low*H+(TSpec62 .aux).penalty*min 0 (4*t)≤yW):
  (4*t≤0 → -6*H≤yW) ∧
  (H≤4*t → -6*H≤yW):=by
 simp only[TSpec62,auxSpec] at w
 omega
private theorem yn64_aux {H G a r w i v L xT yW:ℤ} (hh:16≤H)
 (ha:0≤a) (hr:0≤r) (hi:0≤ i) (hv:0≤v) (ws:3*w≤2*r+3*i-4*v)
 (f:Near (TSpec62 .aux) G H a r w i L xT yW):
  (G=H → 15*H-24*(r+i)≤yW) ∧
  (2*H≤G → 8*G-14*(r+i)-4*H≤yW):=by
 obtain ⟨M,choice,_,_,_,rest,one⟩:=f
 simp only[TSpec62,auxSpec] at rest one
 constructor
 ·intro eq
  specialize one eq
  omega
 intro lo
 specialize rest (by omega)
 omega
private theorem ym64_aux {H t L xT yW:ℤ} (hh:16≤H)
 (w:Main (TSpec62 .aux) H t L xT yW):
  (4*t≤2*H → -6*H≤yW) ∧
  (4*t=3*H → 0≤yW) ∧
  (4*t=4*H → 3*H≤yW) ∧
  (4*t=5*H → -2*H≤yW) ∧
  (4*t=6*H → -6*H≤yW) ∧
  (7*H≤4*t → -6*H≤yW):=by
 simp only[Main,TSpec62,auxSpec] at w
 omega
private theorem ym64_skip {H t L xT yW:ℤ} (hh:16≤H) (w:Main (TSpec62 .skip) H t L xT yW)
  (eq:4*t=6*H):False:=by
 norm_num[Main,TSpec62,skipSpec] at w
 omega
