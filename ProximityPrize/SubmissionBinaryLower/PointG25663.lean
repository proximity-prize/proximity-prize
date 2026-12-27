import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17645627 (.sub (.v 0) (.v 1))) (.mul 17815985 (.v 1))) (.mul (-16734801) (.v 2))) (.mul 3737169 (.v 3))) (.mul 10089815 (.sub (.v 4) (.v 5)))) (.mul (-13826383) (.v 6))) (.mul (-2833597) (.sub (.v 7) (.v 5)))) (.mul 150000050 (.v 8))) (.mul 251554 (.v 9))) (.mul 2078353 (.v 10))) (.mul 150000020 (.v 11))) (.mul 494514 (.v 12))) (.mul 115518 (.v 13))) (.mul 336326 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fr17:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr20:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr22:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr23:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr25:FQ.R:=.le (.mul (-4) (.k 256)) (.v 14)
private noncomputable def fr26:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr27:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr29:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr30:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr31:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr32:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr33:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr34:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr38:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr42:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr43:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr44:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 256)
private noncomputable def fr45:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr46:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr48:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr49:FQ.R:=.le (.v 3) (.k 71)
private noncomputable def fr50:FQ.R:=.le (.v 9) (.k 999)
private noncomputable def fr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr54:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr55:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 256)
private noncomputable def fr56:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr57:FQ.R:=.le (.v 2) (.k 71)
private noncomputable def fr58:FQ.R:=.le (.v 6) (.k 999)
private noncomputable def fr59:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr60:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr61:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr62:FQ.R:=.le (.v 3) (.k 70)
private noncomputable def fr63:FQ.R:=.le (.add (.k 999) (.k 1)) (.v 9)
private noncomputable def fr64:FQ.R:=.le (.add (.k 70) (.k 1)) (.v 3)
private noncomputable def fr65:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr66:FQ.R:=.le (.add (.k 71) (.k 1)) (.v 3)
private noncomputable def fr67:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr68:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr69:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr70:FQ.R:=.le (.mul (-8) (.k 256)) (.v 14)
private noncomputable def fr71:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr72:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr74:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr75:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fr76:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr77:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17645627 (.sub (.v 0) (.v 1))) (.mul 17815985 (.v 1))) (.mul (-16734801) (.v 2))) (.mul 3737169 (.v 3))) (.mul 10089815 (.sub (.v 4) (.v 5)))) (.mul (-13826383) (.v 6))) (.mul (-2833597) (.sub (.v 7) (.v 5)))) (.mul 150000050 (.v 8))) (.mul 27652916 (.v 6))) (.mul 251554 (.v 9))) (.mul 2078353 (.v 10))) (.mul (-5351489) (.v 16))) (.mul 150000020 (.v 11))) (.mul 494514 (.v 12))) (.mul 115518 (.v 13))) (.mul 336326 (.v 14))) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr79:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 8)
private noncomputable def fr80:FQ.R:=.le (.k 256) (.v 16)
private noncomputable def fr81:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr82:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr83:FQ.R:=.le (.add (.mul (-12) (.k 256)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr84:FQ.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fr85:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 255))
private noncomputable def fr86:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr88:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr89:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr90:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr91:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17645627 (.sub (.v 0) (.v 1))) (.mul 17815985 (.v 1))) (.mul (-16734801) (.v 2))) (.mul 3737169 (.v 3))) (.mul 10089815 (.sub (.v 4) (.v 5)))) (.mul (-13826383) (.v 6))) (.mul (-2833597) (.sub (.v 7) (.v 5)))) (.mul 150000050 (.v 8))) (.mul 27652916 (.v 6))) (.mul 251554 (.v 9))) (.mul 2078353 (.v 10))) (.mul (-5351489) (.v 15))) (.mul 150000020 (.v 11))) (.mul 494514 (.v 12))) (.mul 115518 (.v 13))) (.mul 336326 (.v 14))) (.k 0)
private noncomputable def fr92:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 8)
private noncomputable def fr93:FQ.R:=.le (.k 256) (.v 15)
private noncomputable def fr94:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr95:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr96:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr97:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr98:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 14)
private noncomputable def fr99:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr100:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr101:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr102:FQ.R:=.le (.mul 5 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr103:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr104:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr105:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fr106:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr107:FQ.R:=.le (.mul (-5) (.k 256)) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr109:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr110:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr111:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 256)) (.v 12)
private noncomputable def fr113:FQ.R:=.le (.mul 2 (.k 256)) (.v 14)
private noncomputable def fr114:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr115:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr116:FQ.R:=.le (.k 256) (.v 13)
private noncomputable def fr117:FQ.R:=.le (.mul 9 (.k 256)) (.v 14)
private noncomputable def fr118:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr119:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr120:FQ.R:=.eq (.v 15) (.k 256)
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.k 256)) (.v 12)
private noncomputable def fr122:FQ.R:=.le (.mul 3 (.k 256)) (.v 13)
private noncomputable def fr123:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 12)
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.k 256)) (.v 16)
private noncomputable def fr125:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr127:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 12)
private noncomputable def fr128:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 13)
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.k 256)) (.v 15)
private noncomputable def fr130:FQ.R:=.le (.add (.mul (-3) (.k 256)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr131:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr132:FQ.R:=.le (.k 256) (.v 7)
private noncomputable def fr133:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr134:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 256))
private noncomputable def fr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 256))
private noncomputable def fr137:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr138:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr139:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr141:FQ.R:=.le (.k 256) (.v 8)
private noncomputable def fr142:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 256))
private noncomputable def fr144:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 114))
private noncomputable def fr145:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr146:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def fr147:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr148:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr149:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr150:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fr151:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 115))
private noncomputable def fr153:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr154:FQ.R:=.le (.k 256) (.v 5)
private noncomputable def fr155:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def fr156:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 3 (.k 256))
private noncomputable def fr157:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 115))
private noncomputable def fr158:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr159:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr160:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr161:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def fr162:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def fr163:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr164:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr165:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr166:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr167:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr168:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr169:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr171:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr172:FQ.R:=.le (.v 3) (.k 166)
private noncomputable def fr173:FQ.R:=.le (.add (.k 166) (.k 1)) (.v 3)
private noncomputable def fr174:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr175:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr176:FQ.R:=.eq (.v 16) (.k 256)
private noncomputable def fr177:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr178:FQ.R:=.le (.k 256) (.v 6)
private noncomputable def fr179:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr180:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr181:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr182:FQ.R:=.le (.v 2) (.k 170)
private noncomputable def fr183:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr184:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr185:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr186:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr187:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 17)))
private noncomputable def fr188:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr189:FQ.R:=.le (.sub (.v 15) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr190:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr191:FQ.R:=.le (.v 9) (.k 824)
private noncomputable def fr192:FQ.R:=.le (.sub (.v 15) (.v 17)) (.v 15)
private noncomputable def fr193:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 17))
private noncomputable def fr194:FQ.R:=.le (.add (.k 824) (.k 1)) (.v 9)
private noncomputable def fr195:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr196:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr197:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr198:FQ.R:=.eq (.v 7) (.k 256)
private noncomputable def fr199:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 256))
private noncomputable def fr200:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr201:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr202:FQ.R:=.le (.v 2) (.k 213)
private noncomputable def fr203:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr204:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr205:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr206:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr207:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr208:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr209:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr210:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr211:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr212:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr213:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr214:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr215:FQ.R:=.eq (.v 16) (.mul 2 (.k 256))
private noncomputable def fr216:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr217:FQ.R:=.eq (.v 16) (.mul 3 (.k 256))
private noncomputable def fr218:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr219:FQ.R:=.le (.mul 4 (.k 256)) (.v 16)
private noncomputable def fr220:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr221:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17730337 (.sub (.v 0) (.v 1))) (.mul 17787734 (.v 1))) (.mul (-16708074) (.v 2))) (.mul 3629808 (.v 3))) (.mul 10175181 (.sub (.v 4) (.v 5)))) (.mul (-13804390) (.v 6))) (.mul (-2802598) (.sub (.v 7) (.v 5)))) (.mul 386645 (.v 8))) (.mul 251154 (.v 9))) (.mul 2211314 (.v 10))) (.mul 20 (.v 11))) (.mul 506365 (.v 12))) (.mul 96331 (.v 13))) (.mul 335045 (.v 14))) (.k 0)
private noncomputable def fr222:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17730337 (.sub (.v 0) (.v 1))) (.mul 17787734 (.v 1))) (.mul (-16708074) (.v 2))) (.mul 3629808 (.v 3))) (.mul 10175181 (.sub (.v 4) (.v 5)))) (.mul (-13804390) (.v 6))) (.mul (-2802598) (.sub (.v 7) (.v 5)))) (.mul 386645 (.v 8))) (.mul 50 (.v 6))) (.mul 251154 (.v 9))) (.mul 2211314 (.v 10))) (.mul (-5329808) (.v 16))) (.mul 20 (.v 11))) (.mul 506365 (.v 12))) (.mul 96331 (.v 13))) (.mul 335045 (.v 14))) (.k 0)
private noncomputable def fr223:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17730337 (.sub (.v 0) (.v 1))) (.mul 17787734 (.v 1))) (.mul (-16708074) (.v 2))) (.mul 3629808 (.v 3))) (.mul 10175181 (.sub (.v 4) (.v 5)))) (.mul (-13804390) (.v 6))) (.mul (-2802598) (.sub (.v 7) (.v 5)))) (.mul 386645 (.v 8))) (.mul 50 (.v 6))) (.mul 251154 (.v 9))) (.mul 2211314 (.v 10))) (.mul (-5329808) (.v 15))) (.mul 20 (.v 11))) (.mul 506365 (.v 12))) (.mul 96331 (.v 13))) (.mul 335045 (.v 14))) (.k 0)
private noncomputable def fr224:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 256 (.neg (.k 49)))
private noncomputable def fr225:FQ.R:=.le (.mul 256 (.add (.neg (.k 49)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr226:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr227:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr228:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr229:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr230:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr231:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr232:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr233:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr234:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr235:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr236:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 256))
private noncomputable def fr237:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr238:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr239:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr240:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def fr241:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fr242:FQ.R:=.le (.sub (.v 6) (.v 8)) (.v 6)
private noncomputable def fr243:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 6) (.v 8))
private noncomputable def fr244:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def fr245:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 0)
private noncomputable def fr246:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 89))
private noncomputable def fr247:FQ.R:=.le (.k 256) (.v 4)
private noncomputable def fr248:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr249:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 256))
private noncomputable def fr250:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def fr251:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr252:FQ.R:=.le (.v 1) (.k 180)
private noncomputable def fr253:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr254:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr255:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 84))
private noncomputable def fr256:FQ.R:=.eq (.v 6) (.k 256)
private noncomputable def fr257:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 4))) (.mul 6 (.k 256))
private noncomputable def fr258:FQ.R:=.le (.v 1) (.k 213)
private noncomputable def fr259:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr260:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def fr261:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def fr262:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr263:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr264:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr265:FQ.R:=.eq (.v 5) (.mul 2 (.k 256))
private noncomputable def fr266:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr267:FQ.R:=.le (.v 2) (.k 341)
private noncomputable def fr268:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr269:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr270:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def fr271:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr46,fr47],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr230,fr47,fr231],[1,1,1]⟩,⟨[fr230,fr245,fr246],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr247,fr248,fr249,fr250,fr251,fr252],[12,(-6),1,(-6),2,10]⟩]
private theorem frk2:FQ.allOk 5 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr153,fr154,fr155,fr156,fr157,fr158,fr159],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr207,fr2,fr208,fr209,fr59,fr210],[2,1,1,1,(-3),1]⟩,⟨[fr153,fr154,fr155,fr156,fr158,fr159,fr157],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr19,fr20,fr3,fr131,fr236,fr239,fr240],[28,12,4,4,(-1),4,12]⟩,⟨[fr207,fr3,fr54,fr21,fr154,fr254,fr255],[5,3,3,3,4,1,6]⟩,⟨[fr207,fr21,fr254,fr265,fr266,fr201,fr267],[7,6,2,(-8),3,3,12]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr3,fr54,fr7,fr178,fr179,fr180,fr181,fr182],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr7,fr179,fr180,fr256,fr257,fr181,fr258,fr46],[4,8,28,24,(-9),8,36,24]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr7,fr19,fr20,fr3,fr41,fr42,fr43,fr44,fr45],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr21,fr54,fr55,fr56,fr57,fr58,fr59,fr60,fr61],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[fr19,fr20,fr18,fr3,fr131,fr132,fr133,fr134,fr135],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr19,fr20,fr18,fr3,fr131,fr132,fr133,fr134,fr136],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr195,fr196,fr197,fr198,fr199,fr200,fr201,fr202],[14,4,12,8,(-3),6,6,12]⟩,⟨[fr19,fr18,fr3,fr131,fr132,fr134,fr236,fr237,fr46],[8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr19,fr20,fr18,fr3,fr131,fr132,fr134,fr236,fr238],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr19,fr20,fr3,fr131,fr132,fr134,fr236,fr237,fr244],[14,6,2,2,12,(-6),1,10,6]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr68,fr19,fr20,fr140,fr3,fr41,fr141,fr142,fr143,fr144],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr19,fr140,fr3,fr41,fr141,fr145,fr142,fr143,fr146,fr147],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr19,fr20,fr3,fr131,fr242,fr132,fr134,fr236,fr237,fr243],[14,6,2,2,6,12,(-6),1,10,6]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,300000100,11230555,340716,300000040,503108,4156706,3592067,10917965,3593269,13141532,1202,(-7473136),989028,231036,672652]⟩,⟨[fr0,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr6,fr7,fr31,fr9,fr24,fr25,fr63,fr64],[4,600000200,1978056,462072,17391200,79471968,681432,600000080,8313412,29024872,8889460,29024872,2833597,1345304,1006216,26283064]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr19,fr20,fr3,fr4,fr68,fr28,fr30,fr9,fr10,fr69,fr70],[12,1800000600,5934168,1386216,7212,214468112,83438108,2044296,1800000240,44163792,791052,1006216,26701656,139222152,(-21273667),4035912]⟩,⟨[fr0,fr1,fr16,fr17,fr18,fr19,fr20,fr3,fr4,fr68,fr28,fr30,fr9,fr10,fr71,fr72],[12,1800000600,5934168,1386216,7212,214468112,83438108,2044296,1800000240,44163792,791052,1006216,26701656,139222152,21273667,4035912]⟩,⟨[fr0,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr5,fr28,fr73,fr31,fr74,fr11,fr75,fr76],[4,600000200,1978056,462072,16136360,54443744,681432,600000080,1006216,8313412,12398048,39169172,13885016,29024872,6053903,1345304]⟩,⟨[fr221,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,386645,5846979,57397,20,251154,2211314,1921032,5450353,1921631,6432406,599,(-3629209),506365,96331,335045]⟩,⟨[fr221,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr6,fr7,fr31,fr9,fr24,fr25,fr63,fr64],[2,773290,1012730,192662,8937798,39386490,114794,40,4422628,14745166,3925816,14745166,1401299,670090,502308,12864812]⟩,⟨[fr221,fr1,fr16,fr17,fr18,fr19,fr20,fr3,fr4,fr68,fr28,fr30,fr9,fr10,fr69,fr70],[1,386645,506365,96331,599,17603343,6701439,57397,20,3274029,202082,83718,2349503,11455486,(-1744632),335045]⟩,⟨[fr221,fr1,fr16,fr17,fr18,fr19,fr20,fr3,fr4,fr68,fr28,fr30,fr9,fr10,fr71,fr72],[1,386645,506365,96331,599,17603343,6701439,57397,20,3274029,202082,83718,2349503,11455486,1744632,335045]⟩,⟨[fr221,fr1,fr16,fr17,fr36,fr2,fr3,fr88,fr4,fr5,fr28,fr73,fr31,fr11,fr75,fr76],[4,1546580,2025460,385324,6958336,59317348,4872856,4643268,80,1004616,8845256,11799820,48259224,34133600,6154641,1340180]⟩]
private theorem frk7:FQ.allOk 15 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr0,fr1,fr16,fr17,fr18,fr19,fr20,fr21,fr3,fr4,fr22,fr23,fr9,fr10,fr24,fr25,fr26],[36,5400001800,17802504,4158648,143978014,716694598,61374598,87188534,6132888,5400000720,4899238,25682768,71304242,544740792,(-85000057),12107736,4156706]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr27,fr28,fr29,fr30,fr31,fr9,fr24,fr25,fr32,fr33],[12,1800000600,5934168,1386216,55776832,2044296,1800000240,139222152,18773268,8199360,1006216,139214940,26701656,(-56079205),4035912,17982216,139222152]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr19,fr3,fr4,fr27,fr6,fr28,fr9,fr10,fr34,fr24,fr25,fr35],[4,600000200,1978056,462072,8075668,28578620,681432,600000080,5031080,2701528,5611884,8900552,43889440,12580104,(-8768249),1345304,503108]⟩,⟨[fr0,fr1,fr16,fr17,fr36,fr2,fr19,fr3,fr4,fr27,fr6,fr7,fr9,fr10,fr24,fr25,fr37],[4,600000200,1978056,462072,7544216,18137828,23552348,681432,600000080,15093240,8313412,29024872,29024872,16220904,(-8768249),1345304,503108]⟩,⟨[fr0,fr1,fr16,fr17,fr19,fr21,fr3,fr4,fr38,fr28,fr8,fr10,fr24,fr25,fr32,fr39,fr40],[4,600000200,1978056,462072,15813404,2404,681432,600000080,3338020,10474602,8075668,41376304,(-8768249),1345304,2161190,7546620,503108]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr4,fr27,fr38,fr28,fr24,fr25,fr32,fr48,fr49,fr50,fr51,fr52],[244,36600012200,120661416,28186392,41567352,36600004880,2823300320,3197181182,885258596,(-709431933),82063544,378140464,35291254,514208336,9203332,4083291444,2132489070]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr4,fr27,fr28,fr31,fr24,fr25,fr32,fr48,fr49,fr50,fr51,fr53],[508,76200025400,251213112,58683144,86541864,76200010160,10071043200,1843079372,6394362364,(-2787334181),170853608,787276048,125888040,4215333272,123986648,2106916544,1168397944]⟩,⟨[fr0,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr27,fr6,fr7,fr31,fr9,fr24,fr25,fr48,fr62],[4,600000200,1978056,462072,4813500,38217112,681432,600000080,40248640,8313412,8900552,29013780,18962712,(-9744103),1345304,503108,3903416]⟩,⟨[fr0,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr6,fr7,fr31,fr9,fr24,fr25,fr48,fr65,fr66],[108,16200005400,53407512,12475944,150088820,1877083464,18398664,16200002160,224462124,240314904,783372060,511993224,79022659,36323208,1509324,8049728,1102066968]⟩,⟨[fr0,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr27,fr6,fr7,fr31,fr9,fr10,fr24,fr25,fr67],[4,600000200,1978056,462072,10972244,24771960,681432,600000080,35217560,8313412,8900552,16696292,18962712,6158744,(-8768249),1345304,503108]⟩,⟨[fr91,fr16,fr17,fr18,fr2,fr3,fr88,fr4,fr5,fr68,fr28,fr92,fr93,fr81,fr24,fr72,fr94],[12,5934168,1386216,70233040,115226008,28327360,26283064,1800000240,3018648,37194144,24940236,1800000600,1962498092,95685356,1930025,4035912,113357680]⟩,⟨[fr91,fr16,fr17,fr18,fr2,fr3,fr4,fr5,fr28,fr29,fr92,fr93,fr81,fr95,fr96,fr97,fr98],[2,989028,231036,16809403,36278768,3626099,300000040,503108,4156706,6199024,300000100,307094941,14129046,3285383,17797819,2243849,672652]⟩,⟨[fr91,fr1,fr18,fr2,fr21,fr3,fr88,fr4,fr5,fr6,fr119,fr81,fr104,fr120,fr121,fr122,fr117],[6,900000300,35116520,92523190,34910186,12233655,11211507,900000120,1509324,12470118,21768654,47842678,1930025,32108934,2967084,693108,2017956]⟩,⟨[fr91,fr1,fr16,fr17,fr2,fr3,fr88,fr4,fr5,fr6,fr120,fr148,fr149,fr150,fr151,fr152,fr51],[12,1800000600,5934168,1386216,132898332,28327360,26283064,1800000240,3018648,24940236,64217868,1930025,4035912,279276076,87074616,165918396,95685356]⟩,⟨[fr91,fr1,fr16,fr17,fr19,fr3,fr88,fr4,fr5,fr6,fr81,fr120,fr148,fr149,fr151,fr160,fr161],[1,150000050,494514,115518,101168895,19534547,19364189,150000020,251554,2078353,40446940,5351489,(-4132648),336326,7256218,26620407,51521801]⟩,⟨[fr91,fr1,fr16,fr17,fr18,fr2,fr3,fr4,fr5,fr6,fr81,fr120,fr148,fr149,fr151,fr160,fr162],[4,600000200,1978056,462072,17391800,137521712,681432,600000080,1006216,8313412,66939204,21405956,2833597,1345304,29024872,29024872,26283064]⟩,⟨[fr91,fr1,fr16,fr19,fr3,fr88,fr4,fr5,fr6,fr81,fr120,fr168,fr14,fr169,fr171,fr151,fr172],[1,150000050,494514,101168895,19534547,19364189,150000020,251554,2078353,40446940,5351489,(-4132648),115518,336326,26620407,7256218,51521801]⟩,⟨[fr91,fr1,fr16,fr18,fr2,fr3,fr4,fr5,fr6,fr81,fr120,fr168,fr14,fr169,fr171,fr151,fr173],[4,600000200,1978056,17391800,137521712,681432,600000080,1006216,8313412,66939204,21405956,2833597,462072,1345304,29024872,29024872,26283064]⟩,⟨[fr221,fr1,fr16,fr17,fr19,fr21,fr3,fr4,fr22,fr23,fr31,fr9,fr10,fr34,fr24,fr25,fr26],[18,6959610,9114570,1733958,154223904,43994747,1033146,360,2309458,13366028,28622776,35247635,171242581,104933063,(-43066192),6030810,2211314]⟩,⟨[fr221,fr1,fr16,fr17,fr2,fr3,fr4,fr27,fr28,fr29,fr30,fr31,fr9,fr24,fr25,fr32,fr33],[2,773290,1012730,192662,9506896,114794,40,22910972,3124012,1108362,167436,22909774,4699006,(-9217007),670090,2719848,22910972]⟩,⟨[fr221,fr1,fr16,fr17,fr18,fr2,fr19,fr21,fr3,fr4,fr27,fr28,fr10,fr24,fr25,fr32,fr35],[2,773290,1012730,192662,1581042,4512774,17428876,4699006,114794,40,2511540,7372583,27934052,(-4326444),670090,2949955,251154]⟩,⟨[fr221,fr1,fr16,fr17,fr36,fr2,fr19,fr3,fr4,fr27,fr6,fr7,fr9,fr10,fr24,fr25,fr37],[1,386645,506365,96331,1883056,4767927,5878824,57397,20,3767310,2211314,7372583,7372583,3920866,(-2163222),335045,125577]⟩,⟨[fr221,fr1,fr16,fr17,fr2,fr19,fr86,fr3,fr4,fr38,fr28,fr10,fr24,fr25,fr32,fr39,fr40],[2,773290,1012730,192662,4510378,7387508,2396,114794,40,5951182,7372583,20401828,(-4326444),670090,2949955,3766112,251154]⟩,⟨[fr221,fr1,fr16,fr17,fr3,fr4,fr27,fr38,fr28,fr24,fr25,fr32,fr48,fr49,fr50,fr51,fr52],[122,47170690,61776530,11752382,7002434,2440,1418426960,1595483895,449727563,(-357779186),40875490,179947255,17730337,279066688,4819886,2038385028,1050635509]⟩,⟨[fr221,fr1,fr16,fr17,fr3,fr4,fr27,fr28,fr31,fr24,fr25,fr32,fr48,fr49,fr50,fr51,fr53],[254,98207830,128616710,24468074,14578838,5080,5045556320,936318041,3190967790,(-1398771377),85101430,374644285,63069454,2150336116,62345792,1052883006,611247002]⟩,⟨[fr221,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr27,fr6,fr7,fr31,fr9,fr24,fr25,fr48,fr62],[2,773290,1012730,192662,2658948,18791862,114794,40,20092320,4422628,4699006,13971976,9722086,(-4877551),670090,251154,2204428]⟩,⟨[fr221,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr6,fr7,fr31,fr9,fr24,fr25,fr48,fr65,fr66],[2,773290,1012730,192662,3031028,34419222,114794,40,4422628,4699006,13971976,9722086,1447809,670090,27906,148832,20120372]⟩,⟨[fr221,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr27,fr6,fr7,fr31,fr9,fr10,fr24,fr25,fr67],[1,386645,506365,96331,2738800,6423723,57397,20,8790390,2211314,2349503,4167336,4861043,1409326,(-2163222),335045,125577]⟩,⟨[fr223,fr1,fr16,fr17,fr36,fr2,fr20,fr3,fr4,fr6,fr7,fr73,fr82,fr83,fr87,fr120,fr224],[2,773290,1012730,192662,22909674,20013270,33416148,114794,40,404164,6156574,22910972,167436,670090,4699006,10659616,228209]⟩,⟨[fr223,fr16,fr17,fr36,fr2,fr20,fr3,fr88,fr4,fr5,fr28,fr29,fr92,fr93,fr24,fr72,fr94],[3,1519095,288993,41413020,20888371,15544733,6604597,6432406,60,753462,6633942,8849865,1159935,42270821,493847,1005135,28550155]⟩,⟨[fr223,fr16,fr17,fr36,fr2,fr20,fr3,fr88,fr4,fr5,fr28,fr29,fr92,fr96,fr100,fr97,fr98],[3,1519095,288993,27692354,49438526,15544733,6604597,6432406,60,753462,6633942,8849865,1159935,14829489,13720666,2521558,1005135]⟩,⟨[fr223,fr1,fr2,fr3,fr4,fr5,fr38,fr28,fr73,fr8,fr226,fr120,fr121,fr122,fr117,fr51,fr227],[1,386645,14780382,57397,20,251154,10855034,2211314,649,2949306,(-3629159),5329808,506365,96331,335045,16708074,6431757]⟩]
private theorem frk8:FQ.allOk 16 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr223,fr1,fr36,fr19,fr3,fr88,fr4,fr5,fr6,fr104,fr120,fr121,fr122,fr117,fr228,fr151,fr46],[2,773290,27608680,21803808,3744602,3629808,40,502308,4422628,10175181,10659616,1012730,192662,670090,28550155,14745166,5954293]⟩,⟨[fr223,fr1,fr36,fr3,fr88,fr4,fr5,fr6,fr38,fr104,fr120,fr121,fr122,fr117,fr51,fr151,fr229],[3,1159935,12862865,5616903,5444712,60,753462,6633942,28550155,987694,15989424,1519095,288993,1005135,24394598,22117749,33893793]⟩,⟨[fr223,fr1,fr36,fr2,fr3,fr4,fr5,fr73,fr119,fr226,fr120,fr121,fr122,fr117,fr51,fr165,fr163],[1,386645,13804340,3925348,57397,20,251154,6432406,7372583,2802598,5329808,506365,96331,335045,16708074,13804989,2211314]⟩,⟨[fr223,fr1,fr36,fr2,fr3,fr88,fr4,fr5,fr6,fr104,fr120,fr121,fr122,fr117,fr232,fr151,fr233],[3,1159935,12862865,33893793,5616903,5444712,60,753462,6633942,987694,15989424,1519095,288993,1005135,24394598,22117749,28550155]⟩,⟨[fr223,fr1,fr16,fr17,fr36,fr2,fr3,fr88,fr4,fr5,fr6,fr120,fr148,fr149,fr150,fr51,fr151],[3,1159935,1519095,288993,41413020,33893793,6604597,6432406,60,753462,6633942,15989424,493847,1005135,28550155,24394598,22117749]⟩,⟨[fr223,fr1,fr16,fr36,fr20,fr3,fr4,fr5,fr6,fr120,fr168,fr14,fr169,fr229,fr239,fr151,fr241],[2,773290,1012730,27608680,33416148,114794,40,502308,4422628,10659616,1401299,192662,670090,68876822,14745166,14745166,12864812]⟩,⟨[fr223,fr1,fr16,fr36,fr2,fr3,fr88,fr4,fr5,fr6,fr120,fr168,fr14,fr169,fr51,fr151,fr171],[3,1159935,1519095,12862865,33893793,6604597,6432406,60,753462,6633942,15989424,493847,288993,1005135,24394598,22117749,28550155]⟩]
private theorem frk9:FQ.allOk 16 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr77,fr16,fr17,fr36,fr78,fr3,fr4,fr6,fr22,fr23,fr73,fr79,fr80,fr81,fr82,fr83,fr84,fr85],[8,3956112,924144,97484681,25291161,1362864,1200000160,11920448,1424135,1424135,56130527,1200000400,1392496630,132454273,196099,2690608,117654071,77066807]⟩,⟨[fr77,fr16,fr17,fr18,fr2,fr86,fr3,fr4,fr6,fr22,fr7,fr73,fr79,fr80,fr81,fr82,fr83,fr87],[8,3956112,924144,18745255,119078206,1424135,1362864,1200000160,11920448,1424135,21018756,81421688,1200000400,1157188488,133878408,196099,2690608,40587264]⟩,⟨[fr77,fr16,fr17,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr79,fr80,fr89,fr83,fr90],[12,5934168,1386216,165918396,64883724,24025660,38989736,50998896,48954600,1800000240,3018648,24940236,29024872,1800000600,1871811948,1158057,4035912,68014608]⟩,⟨[fr77,fr16,fr17,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr79,fr80,fr24,fr72,fr90],[12,5934168,1386216,165918396,64883724,24025660,38989736,50998896,48954600,1800000240,3018648,24940236,29024872,1800000600,1871811948,13265793,4035912,68014608]⟩,⟨[fr77,fr16,fr17,fr2,fr3,fr4,fr22,fr28,fr29,fr23,fr79,fr80,fr81,fr99,fr100,fr101,fr102,fr25],[4,1978056,462072,95943400,681432,600000080,1006216,8313412,9379400,1006216,600000200,603353012,56553588,24758768,241240,38357656,5749601,1345304]⟩,⟨[fr77,fr16,fr17,fr2,fr3,fr4,fr22,fr28,fr29,fr23,fr79,fr80,fr81,fr99,fr100,fr101,fr103,fr72],[4,1978056,462072,95943400,681432,600000080,1006216,8313412,9379400,1006216,600000200,603353012,56553588,24758768,241240,38357656,5749601,1345304]⟩,⟨[fr91,fr1,fr18,fr2,fr3,fr88,fr4,fr5,fr28,fr29,fr93,fr81,fr104,fr13,fr105,fr109,fr107,fr110],[6,900000300,53713592,39015932,12233655,11211507,900000120,1509324,12470118,18597072,81248746,29245606,1930025,2967084,693108,28339420,2017956,28339420]⟩,⟨[fr91,fr1,fr18,fr2,fr3,fr88,fr4,fr5,fr28,fr29,fr93,fr81,fr104,fr114,fr112,fr14,fr113,fr110],[6,900000300,53713592,39015932,12233655,11211507,900000120,1509324,12470118,18597072,81248746,29245606,1930025,28339420,2967084,693108,2017956,28339420]⟩,⟨[fr91,fr1,fr18,fr2,fr3,fr88,fr4,fr5,fr28,fr29,fr93,fr81,fr104,fr118,fr112,fr116,fr117,fr110],[6,900000300,53713592,39015932,12233655,11211507,900000120,1509324,12470118,18597072,81248746,29245606,1930025,28339420,2967084,693108,2017956,28339420]⟩,⟨[fr91,fr18,fr2,fr3,fr4,fr5,fr6,fr73,fr119,fr92,fr81,fr104,fr126,fr127,fr128,fr129,fr130,fr110],[6,43657638,75765459,1022148,900000120,1509324,12470118,22423014,10557147,900000300,39301560,5667194,19219235,2967084,693108,906747606,2017956,9714060]⟩,⟨[fr77,fr1,fr17,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr81,fr137,fr138,fr69,fr13,fr139],[12,1800000600,1386216,497680216,77456756,127932936,125888640,1800000240,3018648,24940236,29024872,148745388,165918396,192335100,(-106481628),51732813,5934168,4035912]⟩,⟨[fr77,fr1,fr16,fr17,fr19,fr3,fr88,fr4,fr5,fr68,fr80,fr81,fr138,fr148,fr149,fr163,fr164,fr161],[2,300000100,989028,231036,78109224,21322156,20981440,300000040,503108,14512436,24790898,27653066,(-17746938),608173,672652,4156706,17746938,32055850]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr2,fr3,fr4,fr5,fr29,fr80,fr138,fr148,fr149,fr165,fr163,fr164,fr162],[2,300000100,989028,231036,27653066,35291254,340716,300000040,503108,33469602,3809458,(-7256218),3230853,672652,18957166,4156706,7256218,20397750]⟩,⟨[fr77,fr1,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr138,fr166,fr13,fr105,fr167],[12,1800000600,165918396,64883724,24025660,38989736,50998896,48954600,1800000240,3018648,24940236,29024872,71811348,(-68014608),13265793,5934168,1386216,4035912]⟩,⟨[fr77,fr1,fr16,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr81,fr138,fr168,fr14,fr169,fr170],[24,3600001200,11868336,322187582,251081062,159698322,155609730,3600000480,6037296,49880472,58049744,489825876,43334142,(-309130806),55381851,2772432,8071824,288502650]⟩,⟨[fr77,fr1,fr16,fr18,fr2,fr3,fr88,fr4,fr5,fr68,fr29,fr80,fr138,fr168,fr14,fr169,fr163,fr164],[4,600000200,1978056,55306132,21627908,16999632,16318200,600000080,1006216,27358468,1666404,23937116,(-22671536),4421931,462072,1345304,8313412,22671536]⟩,⟨[fr77,fr1,fr17,fr18,fr2,fr3,fr4,fr22,fr23,fr81,fr174,fr138,fr175,fr176,fr177,fr13,fr25,fr26],[108,16200005400,12475944,1272514088,499924002,18398664,16200002160,14697714,219656788,826656280,528856500,1443961016,190261360,1350456844,(-255000171),53407512,36323208,12470118]⟩,⟨[fr77,fr1,fr17,fr3,fr4,fr6,fr28,fr23,fr138,fr175,fr176,fr177,fr13,fr25,fr183,fr184,fr185,fr186],[28,4200001400,3234504,4770024,4200000560,41401346,16792538,56529676,117632236,68275100,385106164,(-61377743),13846392,9417128,138944352,3521756,665031628,755380512]⟩,⟨[fr77,fr1,fr17,fr2,fr3,fr4,fr28,fr81,fr138,fr176,fr177,fr13,fr25,fr32,fr190,fr184,fr188,fr191],[4,600000200,462072,100998932,681432,600000080,14512436,66939204,34881282,91168520,(-12433069),1978056,1345304,6199024,26185382,869590,37818454,732964]⟩,⟨[fr77,fr1,fr17,fr2,fr3,fr4,fr28,fr80,fr138,fr177,fr13,fr25,fr32,fr203,fr204,fr205,fr51,fr206],[12,1800000600,1386216,296893604,2044296,1800000240,43537308,19371924,(-41794896),33171549,5934168,4035912,18597072,17380708,26701656,1509324,275086456,237905184]⟩,⟨[fr77,fr1,fr17,fr18,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr177,fr13,fr25,fr32,fr211,fr212],[12,1800000600,1386216,252807632,9477576,2044296,1800000240,43537308,210295188,119550368,316856208,219728812,(-41397987),5934168,4035912,18597072,56888136,3018648]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr2,fr3,fr4,fr22,fr23,fr81,fr174,fr138,fr175,fr176,fr103,fr70,fr26],[108,16200005400,53407512,12475944,1272514088,499924002,18398664,16200002160,14697714,219656788,826656280,528856500,1443961016,190261360,1350456844,255000171,36323208,12470118]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr2,fr19,fr3,fr4,fr28,fr138,fr175,fr176,fr103,fr70,fr32,fr190,fr184],[12,1800000600,5934168,1386216,143504804,69054188,116389300,2044296,1800000240,43537308,37506832,79301728,139231532,26304747,4035912,18597072,22413592,1509324]⟩,⟨[fr77,fr1,fr16,fr17,fr2,fr3,fr4,fr28,fr81,fr174,fr175,fr213,fr176,fr103,fr70,fr32,fr203,fr205],[12,1800000600,5934168,1386216,150101006,2044296,1800000240,43537308,61330990,5031080,50486152,23784496,139231532,26304747,4035912,18597072,32271506,1509324]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr103,fr70,fr32,fr211,fr212],[12,1800000600,5934168,1386216,252807632,9477576,2044296,1800000240,43537308,210295188,119550368,316856208,219728812,41397987,4035912,18597072,56888136,3018648]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr2,fr3,fr4,fr22,fr23,fr81,fr174,fr138,fr175,fr176,fr72,fr214,fr26],[108,16200005400,53407512,12475944,1272514088,499924002,18398664,16200002160,14697714,219656788,826656280,528856500,1443961016,190261360,1350456844,36323208,255000171,12470118]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr2,fr19,fr3,fr4,fr28,fr138,fr175,fr176,fr72,fr214,fr32,fr190,fr184],[12,1800000600,5934168,1386216,143504804,69054188,116389300,2044296,1800000240,43537308,37506832,79301728,139231532,4035912,26304747,18597072,22413592,1509324]⟩,⟨[fr77,fr1,fr16,fr17,fr2,fr3,fr4,fr28,fr81,fr174,fr138,fr175,fr176,fr72,fr214,fr32,fr203,fr205],[12,1800000600,5934168,1386216,173885502,2044296,1800000240,43537308,132684478,52600072,142706976,26701656,139231532,4035912,26304747,18597072,8487010,1509324]⟩,⟨[fr77,fr1,fr16,fr17,fr18,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr72,fr214,fr32,fr211,fr212],[12,1800000600,5934168,1386216,252807632,9477576,2044296,1800000240,43537308,210295188,119550368,316856208,219728812,4035912,41397987,18597072,56888136,3018648]⟩,⟨[fr77,fr16,fr17,fr18,fr2,fr3,fr88,fr4,fr5,fr6,fr7,fr23,fr174,fr138,fr175,fr215,fr216,fr167],[14,6923196,1617252,209969936,100570560,28545195,26160183,2100000280,3521756,29096942,61845430,54477494,16398474,(-5282072),18792247,(-2101237894),(-2100000700),4708564]⟩,⟨[fr77,fr16,fr17,fr18,fr2,fr3,fr88,fr4,fr5,fr6,fr7,fr23,fr174,fr138,fr175,fr217,fr218,fr167],[42,20769588,4851756,629909808,301711680,85635585,78480549,6300000840,10565268,87290826,185536290,163432482,49195422,(-15846216),56376741,(-4203712982),2100000700,14125692]⟩,⟨[fr77,fr16,fr17,fr18,fr2,fr3,fr88,fr4,fr5,fr6,fr7,fr23,fr174,fr138,fr175,fr219,fr220,fr167],[14,6923196,1617252,209969936,100570560,28545195,26160183,2100000280,3521756,29096942,61845430,54477494,16398474,(-5282072),18792247,1237194,2100000700,4708564]⟩]
private theorem frk10:FQ.allOk 17 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr222,fr16,fr17,fr36,fr20,fr78,fr3,fr4,fr22,fr28,fr23,fr73,fr79,fr80,fr82,fr83,fr84,fr85],[4,2025460,385324,93148576,66147669,24199209,229588,80,684627,6285344,684627,16145719,1546580,98163122,106663,1340180,58967887,38615843]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr2,fr20,fr78,fr3,fr4,fr22,fr28,fr29,fr23,fr83,fr87,fr176,fr225],[2,773290,1012730,192662,14370438,29517472,28520854,18892508,114794,40,502308,4422628,4392986,502308,670090,12735934,10659616,106663]⟩,⟨[fr222,fr16,fr17,fr36,fr20,fr3,fr4,fr6,fr22,fr7,fr29,fr23,fr73,fr82,fr83,fr84,fr215,fr216],[4,2025460,385324,54532733,27531826,229588,80,6285344,684627,50244364,38615843,684627,40344928,106663,1340180,20352044,(-20931436),(-1546580)]⟩,⟨[fr222,fr16,fr17,fr36,fr20,fr3,fr4,fr6,fr22,fr7,fr29,fr23,fr73,fr82,fr83,fr84,fr217,fr218],[12,6076380,1155972,163598199,82595478,688764,240,18856032,2053881,150733092,115847529,2053881,121034784,319989,4020540,61056132,(-61247728),1546580]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr20,fr78,fr3,fr4,fr6,fr22,fr29,fr23,fr82,fr83,fr84,fr219,fr220],[4,2025460,385324,54532733,9899436,37431262,40344928,229588,80,6285344,684627,28716407,684627,106663,1340180,20352044,19384856,1546580]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr79,fr80,fr89,fr83,fr90],[6,3038190,577986,82826040,33527400,11636218,19515020,24629256,24284874,120,1506924,13267884,14745166,2319870,38861394,666915,2010270,34260186]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr28,fr23,fr79,fr80,fr24,fr72,fr90],[6,3038190,577986,82826040,33527400,2790962,28360276,24629256,24284874,120,1506924,13267884,5899910,2319870,38861394,6697725,2010270,34260186]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr20,fr3,fr4,fr22,fr28,fr29,fr23,fr79,fr99,fr100,fr101,fr102,fr25],[1,506365,96331,12128382,24204990,14260427,57397,20,251154,2211314,2196493,251154,386645,4943163,1424804,9446254,1409760,335045]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr20,fr3,fr4,fr22,fr28,fr29,fr23,fr79,fr99,fr100,fr101,fr103,fr72],[1,506365,96331,12128382,24204990,14260427,57397,20,251154,2211314,2196493,251154,386645,4943163,1424804,9446254,1409760,335045]⟩,⟨[fr223,fr1,fr36,fr2,fr3,fr88,fr4,fr5,fr6,fr7,fr29,fr93,fr104,fr13,fr105,fr109,fr107,fr110],[6,2319870,82826040,10687276,11233806,10889424,120,1506924,13267884,4553698,48789196,82221772,1975388,3038190,577986,28550155,2010270,28550155]⟩,⟨[fr223,fr1,fr36,fr2,fr3,fr88,fr4,fr5,fr6,fr7,fr29,fr93,fr104,fr114,fr112,fr14,fr113,fr110],[6,2319870,82826040,10687276,11233806,10889424,120,1506924,13267884,4553698,48789196,82221772,1975388,28550155,3038190,577986,2010270,28550155]⟩,⟨[fr223,fr1,fr36,fr2,fr3,fr88,fr4,fr5,fr6,fr7,fr29,fr93,fr104,fr118,fr112,fr116,fr117,fr110],[6,2319870,82826040,10687276,11233806,10889424,120,1506924,13267884,4553698,48789196,82221772,1975388,28550155,3038190,577986,2010270,28550155]⟩,⟨[fr223,fr36,fr2,fr3,fr88,fr4,fr5,fr28,fr29,fr8,fr92,fr104,fr126,fr127,fr128,fr129,fr130,fr110],[3,33992485,16826272,5616903,5444712,60,753462,6633942,1429330,7420535,1159935,987694,11482634,1519095,288993,4464483,1005135,4823493]⟩,⟨[fr222,fr1,fr17,fr36,fr19,fr3,fr4,fr5,fr6,fr28,fr23,fr80,fr234,fr137,fr138,fr69,fr13,fr139],[16,6186320,1541296,149948092,39876198,142761048,320,4018464,11680345,23700679,23519990,103605748,70921348,15404210,(-94441338),20941442,8101840,5360720]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr2,fr3,fr88,fr4,fr5,fr68,fr80,fr138,fr148,fr149,fr51,fr163,fr164],[2,773290,1012730,192662,27608680,11175800,8209752,8094958,40,502308,14745166,12180508,(-11420062),2232575,670090,1036316,4422628,11420062]⟩,⟨[fr222,fr1,fr16,fr17,fr2,fr3,fr4,fr6,fr22,fr81,fr138,fr176,fr148,fr149,fr232,fr235,fr151,fr160],[1,386645,506365,96331,21651852,57397,20,2211314,251154,11707289,9446254,24222316,(-1409760),335045,5000785,9195100,7372583,25260475]⟩,⟨[fr222,fr1,fr36,fr2,fr19,fr3,fr4,fr5,fr6,fr28,fr23,fr80,fr234,fr138,fr166,fr13,fr105,fr167],[2,773290,19513722,3080842,2288788,16304710,40,502308,2037701,2384927,3325104,12180508,8094958,(-11420062),2232575,1012730,192662,670090]⟩,⟨[fr222,fr1,fr16,fr36,fr2,fr3,fr88,fr4,fr5,fr68,fr80,fr138,fr168,fr14,fr169,fr51,fr163,fr164],[2,773290,1012730,27608680,11175800,8209752,8094958,40,502308,14745166,12180508,(-11420062),2232575,192662,670090,1036316,4422628,11420062]⟩,⟨[fr222,fr1,fr16,fr36,fr2,fr3,fr4,fr5,fr6,fr138,fr176,fr168,fr14,fr169,fr232,fr235,fr151,fr253],[1,386645,506365,13804340,17730337,57397,20,251154,2211314,6432406,18194620,(-907452),96331,335045,16708074,6432406,7372583,20237395]⟩,⟨[fr222,fr1,fr17,fr36,fr20,fr3,fr4,fr22,fr29,fr23,fr174,fr138,fr175,fr176,fr177,fr13,fr25,fr26],[81,31318245,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,1022514234,(-193797864),41015565,27138645,9950913]⟩,⟨[fr222,fr1,fr17,fr36,fr3,fr4,fr28,fr138,fr176,fr177,fr13,fr25,fr32,fr190,fr184,fr259,fr51,fr229],[2,773290,192662,17886594,114794,40,7372583,12711256,36082128,(-4326444),1012730,670090,2949955,10199716,251154,19921802,33416148,24912206]⟩,⟨[fr222,fr1,fr17,fr36,fr3,fr4,fr28,fr138,fr176,fr177,fr13,fr25,fr32,fr183,fr184,fr51,fr206,fr260],[164,63409780,15798284,2084078744,9413108,3280,604551806,739426568,2352941648,(-92429251),83043860,54947380,241896310,89916508,64951006,2650207628,2823611748,88712756]⟩,⟨[fr222,fr1,fr17,fr36,fr2,fr86,fr3,fr4,fr28,fr138,fr176,fr13,fr25,fr32,fr183,fr51,fr206,fr261],[6,2319870,577986,30914924,54470906,35095528,344382,120,22117749,(-9139970),13698908,3038190,2010270,8849865,25955558,74292886,21778848,1506924]⟩,⟨[fr222,fr1,fr17,fr36,fr2,fr3,fr4,fr6,fr138,fr175,fr176,fr177,fr13,fr25,fr184,fr232,fr235,fr151],[3,1159935,288993,41413020,12107834,172191,60,6633942,9105983,25260475,34201390,(-6489666),1519095,1005135,376731,(-50917678),5338673,22117749]⟩,⟨[fr222,fr1,fr17,fr36,fr2,fr3,fr4,fr28,fr138,fr176,fr177,fr13,fr25,fr32,fr205,fr51,fr206,fr260],[80,30931600,7706480,1694153840,1388936628,4591760,1600,294903320,(-147451660),131481320,166640705,40509200,26803600,117998200,14745166,1631549240,1546754100,9398012]⟩,⟨[fr222,fr1,fr17,fr36,fr2,fr86,fr3,fr4,fr28,fr80,fr138,fr177,fr13,fr25,fr32,fr51,fr206,fr261],[8,3093160,770648,110434720,141842696,29490332,459176,160,29490332,16342200,(-29490332),12977779,4050920,2680360,11799820,133664592,80949580,2009232]⟩,⟨[fr222,fr1,fr17,fr36,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr177,fr13,fr25,fr32,fr211,fr212],[6,2319870,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,108587420,(-20513952),3038190,2010270,8849865,29166258,1506924]⟩,⟨[fr222,fr1,fr17,fr19,fr20,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr177,fr13,fr25,fr32,fr211,fr212],[6,2319870,577986,4822710,38518052,344382,120,22117749,66553102,59935924,158176134,108587420,(-20513952),3038190,2010270,8849865,29166258,1506924]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr20,fr3,fr4,fr22,fr29,fr23,fr174,fr138,fr175,fr176,fr103,fr70,fr26],[81,31318245,41015565,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,1022514234,193797864,27138645,9950913]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr19,fr86,fr3,fr4,fr28,fr138,fr175,fr176,fr103,fr70,fr32,fr183,fr184],[6,2319870,3038190,577986,34394704,29188352,13538322,344382,120,22117749,18211966,26305282,68402780,12979332,2010270,8849865,24215668,753462]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr28,fr29,fr138,fr175,fr213,fr176,fr103,fr70,fr32,fr205],[6,2319870,3038190,577986,87217934,13538322,344382,120,18399529,7436440,(-7534620),26970311,12873293,68402780,12979332,2010270,5131645,753462]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr103,fr70,fr32,fr211,fr212],[6,2319870,3038190,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,108587420,20513952,2010270,8849865,29166258,1506924]⟩]
private theorem frk11:FQ.allOk 17 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr222,fr1,fr16,fr17,fr36,fr20,fr3,fr4,fr22,fr29,fr23,fr174,fr138,fr175,fr176,fr72,fr214,fr26],[81,31318245,41015565,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,1022514234,27138645,193797864,9950913]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr19,fr86,fr3,fr4,fr28,fr138,fr175,fr176,fr72,fr214,fr32,fr183,fr184],[6,2319870,3038190,577986,34394704,29188352,13538322,344382,120,22117749,18211966,26305282,68402780,2010270,12979332,8849865,24215668,753462]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr2,fr3,fr4,fr28,fr29,fr138,fr175,fr213,fr176,fr72,fr214,fr32,fr205],[6,2319870,3038190,577986,87217934,13538322,344382,120,18399529,7436440,(-7534620),26970311,12873293,68402780,2010270,12979332,5131645,753462]⟩,⟨[fr222,fr1,fr16,fr17,fr36,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr176,fr72,fr214,fr32,fr211,fr212],[6,2319870,3038190,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,108587420,2010270,20513952,8849865,29166258,1506924]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr19,fr3,fr4,fr5,fr6,fr28,fr23,fr234,fr138,fr215,fr216,fr167,fr262],[2,1012730,192662,19513722,3080842,2288788,16304710,40,502308,2037701,2384927,3325104,8094958,(-11420062),(-12953798),(-773290),670090,2232575]⟩,⟨[fr222,fr17,fr36,fr2,fr19,fr3,fr4,fr5,fr6,fr28,fr23,fr234,fr138,fr215,fr216,fr167,fr263,fr13],[2,192662,19513722,3080842,2288788,16304710,40,502308,2037701,2384927,3325104,8094958,(-11420062),(-12953798),(-773290),670090,2232575,1012730]⟩,⟨[fr222,fr16,fr17,fr36,fr20,fr3,fr4,fr22,fr29,fr23,fr174,fr138,fr175,fr215,fr216,fr167,fr264,fr26],[81,41015565,7802811,698250386,193156627,4649157,1620,10392561,124166310,124501261,359754028,1014907949,227882449,991195989,(-31318245),27138645,193797864,9950913]⟩,⟨[fr222,fr16,fr17,fr36,fr19,fr86,fr3,fr4,fr28,fr138,fr175,fr215,fr216,fr167,fr264,fr32,fr183,fr184],[6,3038190,577986,34394704,29188352,13538322,344382,120,22117749,18211966,26305282,66082910,(-2319870),2010270,12979332,8849865,24215668,753462]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr3,fr4,fr28,fr174,fr138,fr215,fr216,fr167,fr264,fr32,fr205,fr51,fr268],[6,3038190,577986,82518928,13538322,344382,120,22117749,30445592,83802156,75480922,(-2319870),2010270,12979332,8849865,753462,115317684,14097018]⟩,⟨[fr222,fr16,fr17,fr36,fr19,fr3,fr4,fr28,fr81,fr174,fr138,fr215,fr216,fr167,fr264,fr32,fr211,fr212],[6,3038190,577986,38518052,4822710,344382,120,22117749,105071154,59935924,158176134,106267550,(-2319870),2010270,20513952,8849865,29166258,1506924]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr19,fr3,fr4,fr5,fr6,fr28,fr23,fr234,fr138,fr217,fr218,fr167,fr269],[6,3038190,577986,58541166,9242526,6866364,48914130,120,1506924,6113103,7154781,9975312,24284874,(-34260186),(-38088104),773290,2010270,6697725]⟩,⟨[fr222,fr36,fr2,fr19,fr3,fr4,fr5,fr6,fr28,fr23,fr234,fr138,fr217,fr218,fr167,fr270,fr13,fr105],[6,58541166,9242526,6866364,48914130,120,1506924,6113103,7154781,9975312,24284874,(-34260186),(-38088104),773290,2010270,6697725,3038190,577986]⟩,⟨[fr222,fr16,fr17,fr36,fr19,fr20,fr3,fr4,fr22,fr28,fr23,fr174,fr138,fr175,fr217,fr218,fr167,fr271],[3,1519095,288993,35384778,12370959,701566,172191,60,753462,6633942,2949955,5274780,13627847,14710915,21372708,386645,1005135,4229280]⟩,⟨[fr222,fr16,fr17,fr36,fr2,fr3,fr4,fr5,fr6,fr28,fr23,fr174,fr234,fr138,fr175,fr219,fr220,fr167],[42,21267330,4045902,465433898,245367618,154862610,840,10548468,53091267,39783921,76693548,38122414,76225968,(-38552274),80035422,5742268,16239090,14071890]⟩]
private theorem frk12:FQ.allOk 17 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr77,fr1,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr104,fr13,fr105,fr106,fr107,fr108],[6,900000300,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,35905674,13265793,2967084,693108,8501826,2017956,8501826]⟩,⟨[fr77,fr1,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr104,fr111,fr112,fr14,fr113,fr108],[6,900000300,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,35905674,13265793,8501826,2967084,693108,2017956,8501826]⟩,⟨[fr77,fr1,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr104,fr115,fr112,fr116,fr117,fr108],[6,900000300,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,35905674,13265793,8501826,2967084,693108,2017956,8501826]⟩,⟨[fr77,fr18,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr79,fr104,fr13,fr105,fr123,fr124,fr125,fr108],[6,82959198,32441862,12012830,19494868,12233655,11211507,900000120,1509324,12470118,14512436,900000300,13265793,519126,693108,2447958,935905974,2017956,8501826]⟩,⟨[fr77,fr1,fr17,fr18,fr2,fr3,fr4,fr28,fr187,fr81,fr138,fr176,fr177,fr13,fr25,fr32,fr184,fr188,fr189],[4,600000200,462072,90082248,116391176,681432,600000080,14512436,41376304,66939204,46407384,114220724,(-8768249),1978056,1345304,6199024,503108,101715320,41376304]⟩,⟨[fr77,fr1,fr17,fr2,fr3,fr4,fr28,fr192,fr81,fr138,fr176,fr177,fr13,fr25,fr32,fr190,fr188,fr193,fr194],[4,600000200,462072,137521712,681432,600000080,14512436,8695900,66939204,8793582,38993120,(-3737169),1978056,1345304,6199024,17489482,29122554,8695900,1006216]⟩,⟨[fr222,fr1,fr36,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr104,fr13,fr105,fr106,fr107,fr108],[12,4639740,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,73083048,26790900,6076380,1155972,17130093,4020540,17130093]⟩,⟨[fr222,fr1,fr36,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr104,fr111,fr112,fr14,fr113,fr108],[12,4639740,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,73083048,26790900,17130093,6076380,1155972,4020540,17130093]⟩,⟨[fr222,fr1,fr36,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr80,fr104,fr115,fr112,fr116,fr117,fr108],[12,4639740,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,73083048,26790900,17130093,6076380,1155972,4020540,17130093]⟩,⟨[fr222,fr36,fr2,fr19,fr86,fr3,fr88,fr4,fr5,fr6,fr23,fr79,fr104,fr13,fr105,fr123,fr124,fr125,fr108],[12,165652080,67054800,23272436,39030040,22467612,21778848,240,3013848,26535768,29490332,4639740,26790900,1007907,1155972,5068473,77722788,4020540,17130093]⟩]
private theorem frk13:FQ.allOk 18 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pointG256_0_63:Rules53 .g 256 ⟨17645627,17815985,-16734801,3737169,10089815,-13826383,-2833597,0,150000050,27652916,251554,2078353,-5351489,150000020,494514,115518,336326⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·rcases step53 k (71) with d2x0|d2x0
     ·rcases step53 p (999) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 5 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 6 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.he.1 h.q.hv.2 z0x0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (70) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz um ut rb ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz um ut rb ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases splitGap53 h.q.hp (by decide) (255) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hK h.b0 h.cz h.pay.pole.1 h.pay.floor av uk cm hg ie lf z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.b0 h.cz h.pay.pole.1 h.pay.floor un uk cm hg ie lf z0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 4 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 5 ζ h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 9 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 uk ur cm ie hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 10 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
      ·rcases step53 k (141) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d1x0 d2x0 d3x0
     ·rcases step53 k (141) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos uv hg high.eq wax0 wax1 d1x0 d1x1 d1x2 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 14 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 k (166) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 16 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d0x1 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 17 ζ h.q.hc h.q.hX h.b0 h.cz h.pay.pole.1 ut av high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d0x3 d1x0 d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.cz ut ay ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0
      ·rcases step53 p (824) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 18 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 5 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz ut ya ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 19 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 20 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 27 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz ut ie lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 30 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk10 31 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av lm high.eq high.w2 g0x0 g0x1 y
theorem pointG256_2_63:Rules53 .g 256 ⟨17730337,17787734,-16708074,3629808,10175181,-13804390,-2802598,0,386645,50,251154,2211314,-5329808,20,506365,96331,335045⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 5 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x2 z0x3
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.limit ut uv rb ez ezr z0x0 z0x1 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d1x0
    ·rcases step53 k (71) with d2x0|d2x0
     ·rcases step53 p (999) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 23 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 24 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d2x0 d3x0 d4x0 d5x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.he.1 h.q.hv.2 z0x0 d0x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (70) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz um ut rb ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.cz um ut rb ezr erz z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases splitGap53 h.q.hp (by decide) (255) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor ut av uk cm hg lf z0x1 d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases splitMultiple53 hb0 (by decide) (-49) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 un uk lf z0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.floor ut uv av z0x1 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av uk lf z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av uk lf z0x1 d0x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.cz h.pay.pole.1 h.pay.floor uv av lf z0x1 d0x0 d2x0 d2x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk8 31 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 1 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 2 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk13 9 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL hX lmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 2 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 d1x0 d1x1 d1x5 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 16 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 5 h.q.hv.1 h.q.ha h.b0 h.so hg high.eq wax0 d0x0 d1x0
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 6 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 3 h.q.hv.1 h.q.hv.2 h.b0 h.so wax0 d2x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 2 h.q.hv.1 h.q.hv.2 h.b0 h.so ya hg high.eq wax0 d0x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 7 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d3x2
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (89) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d0x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk9 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk2 0 hg high.eq wax0 d1x1 d1x3 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 19 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha hg lm d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.ha lm high.eq g0x0 wax0 d0x1 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 20 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d4x0
       ·rcases step53 p (834) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 21 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut high.eq g0x0 wax1 wax2 d0x0 d0x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.he.2 lm high.eq g0x0 wax0 d0x1 d1x0 d2x0
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut hg high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 26 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 27 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk11 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut uv high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x2 d1x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 r (341) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 5 h.q.he.2 h.q.ha lm g0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk12 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
