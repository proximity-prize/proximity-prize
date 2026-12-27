import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 4527347 (.v 3))) (.mul 9266448 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-3155729) (.sub (.v 7) (.v 5)))) (.mul 143519 (.v 8))) (.mul 250950 (.v 9))) (.mul 1618444 (.v 10))) (.mul 20 (.v 11))) (.mul 410616 (.v 12))) (.mul 166709 (.v 13))) (.mul 250758 (.v 14))) (.k 0)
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
private noncomputable def fr16:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)





private noncomputable def fr23:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr25:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr26:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr27:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def fr28:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def fr29:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr34:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr35:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr36:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr42:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr47:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr48:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr49:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr50:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def fr51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr52:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr54:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr55:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr56:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr57:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def fr58:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr59:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr60:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def fr61:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr62:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr63:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr64:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr65:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr66:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr67:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def fr68:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def fr69:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def fr70:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def fr71:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr72:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr73:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def fr74:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fr75:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def fr76:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def fr78:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def fr79:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def fr80:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def fr81:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def fr82:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr83:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 9)
private noncomputable def fr84:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)

private noncomputable def fr86:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr87:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr88:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr89:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fr90:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)
private noncomputable def fr91:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)

private noncomputable def fr93:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr94:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr95:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)

private noncomputable def fr97:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr98:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr99:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr100:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fr101:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr102:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fr103:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def fr104:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr105:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 4527347 (.v 3))) (.mul 9266448 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-3155729) (.sub (.v 7) (.v 5)))) (.mul 143519 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1618444 (.v 10))) (.mul (-4647349) (.v 15))) (.mul 20 (.v 11))) (.mul 410616 (.v 12))) (.mul 166709 (.v 13))) (.mul 250758 (.v 14))) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 8)
private noncomputable def fr107:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def fr108:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr109:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr110:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr111:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr113:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 4527347 (.v 3))) (.mul 9266448 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-3155729) (.sub (.v 7) (.v 5)))) (.mul 143519 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1618444 (.v 10))) (.mul (-4647349) (.v 16))) (.mul 20 (.v 11))) (.mul 410616 (.v 12))) (.mul 166709 (.v 13))) (.mul 250758 (.v 14))) (.k 0)
private noncomputable def fr114:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 8)
private noncomputable def fr115:FQ.R:=.le (.k 32) (.v 16)
private noncomputable def fr116:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr117:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr118:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17773454 (.sub (.v 0) (.v 1))) (.mul 17773354 (.v 1))) (.mul (-16694470) (.v 2))) (.mul 4527347 (.v 3))) (.mul 9266448 (.sub (.v 4) (.v 5)))) (.mul (-13793195) (.v 6))) (.mul (-3155729) (.sub (.v 7) (.v 5)))) (.mul 143519 (.v 8))) (.mul 50 (.v 6))) (.mul 250950 (.v 9))) (.mul 1618444 (.v 10))) (.mul (-4647349) (.v 17))) (.mul 20 (.v 11))) (.mul 410616 (.v 12))) (.mul 166709 (.v 13))) (.mul 250758 (.v 14))) (.k 0)
private noncomputable def fr119:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr120:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr121:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 8)
private noncomputable def fr122:FQ.R:=.le (.k 32) (.v 17)
private noncomputable def fr123:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr124:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def fr125:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def fr126:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def fr127:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr128:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def fr129:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr130:FQ.R:=.le (.mul 4 (.k 32)) (.v 15)
private noncomputable def fr131:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.k 32)) (.v 16)
private noncomputable def fr133:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr134:FQ.R:=.eq (.v 16) (.mul 3 (.k 32))
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr136:FQ.R:=.le (.mul 4 (.k 32)) (.v 16)

private noncomputable def fr138:FQ.R:=.le (.v 15) (.v 4)
private noncomputable def fr139:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fr140:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr141:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 13)
private noncomputable def fr142:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr143:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def fr145:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def fr147:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr148:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr149:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr150:FQ.R:=.le (.mul (-5) (.k 32)) (.v 13)
private noncomputable def fr151:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr152:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def fr153:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def fr154:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def fr155:FQ.R:=.le (.mul 4 (.k 32)) (.v 12)
private noncomputable def fr156:FQ.R:=.le (.mul 6 (.k 32)) (.v 14)
private noncomputable def fr157:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def fr158:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fr160:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def fr161:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fr162:FQ.R:=.le (.mul 9 (.k 32)) (.v 13)
private noncomputable def fr163:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def fr164:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr166:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 12)
private noncomputable def fr167:FQ.R:=.eq (.v 16) (.k 32)
private noncomputable def fr168:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr169:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def fr170:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr171:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr172:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr173:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr174:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr175:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr176:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr177:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr178:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 32))
private noncomputable def fr179:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr180:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr181:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr183:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr184:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr185:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr186:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr187:FQ.R:=.le (.sub (.v 18) (.k 32)) (.v 12)
private noncomputable def fr188:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr189:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 12)
private noncomputable def fr190:FQ.R:=.le (.add (.mul (-2) (.k 32)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr191:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr192:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr193:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr194:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def fr195:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr196:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr197:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def fr198:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))


private noncomputable def fr201:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr202:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr203:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr204:FQ.R:=.le (.mul (-9) (.k 32)) (.v 13)




private noncomputable def fr209:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fr210:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fr211:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr212:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fr213:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fr214:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr215:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr216:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def fr217:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def fr218:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def fr219:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def fr220:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr221:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def fr222:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr223:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fr224:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def fr225:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fr226:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr227:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr228:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fr229:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr230:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr231:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def fr232:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr233:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr234:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def fr235:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr236:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr237:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def fr238:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5)))) (.add (.mul 3 (.sub (.v 4) (.v 0))) (.v 3))
private noncomputable def fr239:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr240:FQ.R:=.le (.v 2) (.k 21)
private noncomputable def fr241:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 0)
private noncomputable def fr242:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 10))
private noncomputable def fr243:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr244:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr245:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr246:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr247:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr248:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr249:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr250:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr251:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr252:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr253:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr254:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
private noncomputable def fr255:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr256:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr257:FQ.R:=.eq (.v 17) (.k 32)
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)

private noncomputable def fr260:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr261:FQ.R:=.eq (.v 16) (.mul 2 (.k 32))
private noncomputable def fr262:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 32))
private noncomputable def fr263:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 32))
private noncomputable def fr264:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr265:FQ.R:=.le (.v 3) (.k 45)
private noncomputable def fr266:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 3)
private noncomputable def fr267:FQ.R:=.eq (.v 5) (.mul 2 (.k 32))
private noncomputable def fr268:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 20))
private noncomputable def fr269:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr270:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 0))
private noncomputable def fr271:FQ.R:=.eq (.v 4) (.mul 2 (.k 32))
private noncomputable def fr272:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 3))
private noncomputable def fr273:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr274:FQ.R:=.le (.v 0) (.k 42)
private noncomputable def fr275:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 4)) (.v 3)) (.v 1))
private noncomputable def fr276:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr277:FQ.R:=.le (.v 0) (.k 45)
private noncomputable def fr278:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 1)
private noncomputable def fr279:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr280:FQ.R:=.le (.v 9) (.k 34)
private noncomputable def fr281:FQ.R:=.le (.mul 2 (.add (.k 20) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr282:FQ.R:=.le (.add (.k 34) (.k 1)) (.v 9)
private noncomputable def fr283:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr284:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr285:FQ.R:=.eq (.v 7) (.mul 2 (.k 32))
private noncomputable def fr286:FQ.R:=.le (.mul 11 (.k 32)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr287:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr288:FQ.R:=.le (.v 2) (.k 45)
private noncomputable def fr289:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr290:FQ.R:=.eq (.v 8) (.mul 2 (.k 32))
private noncomputable def fr291:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr292:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr293:FQ.R:=.le (.add (.k 45) (.k 1)) (.v 2)
private noncomputable def fr294:FQ.R:=.le (.v 6) (.k 32)
private noncomputable def fr295:FQ.R:=.le (.v 5) (.k 85)
private noncomputable def fr296:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr297:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr298:FQ.R:=.eq (.v 6) (.mul 2 (.k 32))
private noncomputable def fr299:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 4)
private noncomputable def fr300:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr301:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr302:FQ.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def fr303:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr304:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr305:FQ.R:=.le (.v 6) (.k 34)
private noncomputable def fr306:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr307:FQ.R:=.le (.v 7) (.k 85)
private noncomputable def fr308:FQ.R:=.le (.add (.k 32) (.k 1)) (.v 9)
private noncomputable def fr309:FQ.R:=.le (.add (.k 85) (.k 1)) (.v 7)
private noncomputable def fr310:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 32))
private noncomputable def fr311:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 32))
private noncomputable def fr312:FQ.R:=.le (.mul 17 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr124,fr125],[1,1]⟩,⟨[fr171,fr180],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr179,fr180,fr181],[1,1,1]⟩,⟨[fr179,fr241,fr242],[1,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr269,fr270,fr271,fr272,fr273,fr274],[2,(-1),(-2),1,1,4]⟩,⟨[fr275,fr271,fr276,fr277,fr170,fr278],[4,8,1,4,4,8]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr236,fr38,fr237,fr238,fr233,fr239,fr240],[7,6,8,2,3,3,12]⟩,⟨[fr236,fr2,fr250,fr61,fr251,fr252],[2,1,1,(-3),1,1]⟩,⟨[fr253,fr250,fr61,fr251,fr254],[1,1,(-5),1,1]⟩,⟨[fr236,fr2,fr250,fr252,fr61,fr251],[2,1,1,1,(-3),1]⟩,⟨[fr236,fr71,fr56,fr38,fr238,fr267,fr268],[5,3,3,3,1,(-4),6]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr236,fr296,fr297,fr298,fr233,fr239,fr299,fr300],[13,2,6,4,3,3,6,6]⟩,⟨[fr236,fr9,fr296,fr297,fr250,fr298,fr239,fr304],[29,24,7,(-3),3,(-34),12,51]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr38,fr56,fr57,fr58,fr59,fr60,fr61,fr62,fr63],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[fr71,fr72,fr57,fr58,fr73,fr74,fr75,fr76],[93,93,(-10),1,15,98,3,60]⟩,⟨[fr3,fr32,fr24,fr71,fr193,fr194,fr195,fr196,fr197],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr32,fr24,fr71,fr193,fr194,fr195,fr196,fr198],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr82,fr283,fr284,fr285,fr233,fr286,fr287,fr288],[14,4,12,8,6,3,6,12]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr86,fr3,fr32,fr214,fr71,fr215,fr216,fr217,fr218,fr219],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr3,fr214,fr71,fr215,fr216,fr220,fr217,fr218,fr221,fr222],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr82,fr289,fr290,fr233,fr286,fr291,fr292,fr293,fr294,fr295],[168,(-44),(-88),84,9,4,4,124,8,164]⟩,⟨[fr82,fr289,fr290,fr233,fr286,fr291,fr292,fr293,fr295,fr305],[168,(-44),(-88),84,9,4,4,124,164,8]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,143519,10090378,10892320,80,100,20,250950,1618444,6111079,6110899,7682296,(-4526827),410616,166709,250758]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[1,143519,10090378,10892320,80,100,250950,1618444,6111079,6110899,7682296,(-4526827),410616,166709,20,250758]⟩,⟨[fr0,fr1,fr23,fr2,fr26,fr6,fr41,fr34,fr35,fr11,fr27,fr28,fr29,fr36,fr55,fr77],[4,574076,1642464,45674384,400,80,24442876,12221438,5313272,30732304,(-4527347),666836,1003032,5747662,5315672,1003800]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr26,fr6,fr34,fr35,fr11,fr27,fr28,fr29,fr36,fr83,fr84],[4,574076,1642464,19127204,45674384,400,80,12221438,5313272,30732304,(-4527347),666836,1003032,5747662,1003800,24442876]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr3,fr26,fr6,fr8,fr9,fr10,fr11,fr28,fr29,fr79,fr77],[1,143519,410616,4526747,14617625,1838426,100,20,1618444,6110719,6110719,3155729,166709,250758,4527347,250950]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr5,fr6,fr7,fr34,fr97,fr35,fr98,fr99,fr100,fr101,fr102],[1,143519,410616,6717015,11055739,100,20,250950,1618444,2873831,7076180,4808945,6110819,1816485,166709,250758]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr5,fr7,fr34,fr97,fr35,fr98,fr99,fr100,fr101,fr16,fr17],[1,143519,410616,6717015,11055739,100,250950,1618444,2873831,7076180,4808945,6110819,1816485,166709,20,250758]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr5,fr6,fr7,fr34,fr97,fr35,fr98,fr99,fr101,fr103,fr104],[1,143519,410616,6717015,11055739,100,20,250950,1618444,2873831,7076180,4808945,6110819,166709,1565727,250758]⟩]
private theorem frk10:FQ.allOk 15 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr0,fr1,fr23,fr24,fr3,fr25,fr26,fr6,fr7,fr9,fr10,fr11,fr27,fr28,fr29,fr30,fr31],[1548,222167412,635633568,7785637632,30702032128,864967648,154800,30960,249284416,3931513668,5999522420,22273013424,(-3482018585),258065532,388173384,169036728,139186184]⟩,⟨[fr0,fr1,fr23,fr3,fr32,fr5,fr6,fr33,fr7,fr34,fr35,fr27,fr28,fr29,fr30,fr36,fr37],[4,574076,1642464,406171004,429996142,400,80,165169122,1003800,12221438,42951142,(-73318113),666836,1003032,12221638,5747662,177390760]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr38,fr26,fr6,fr33,fr34,fr11,fr27,fr28,fr29,fr30,fr36,fr39],[28,4018532,11497248,66433844,331034344,29160028,2800,560,34428948,85550066,434372752,(-68232533),4667852,7021224,704052,40233634,3513300]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr33,fr8,fr9,fr35,fr10,fr11,fr27,fr28,fr29,fr30,fr40],[212,30426028,87050592,1840292448,21200,4240,776232588,343110128,1208318780,159210768,1251895604,1358259056,(-549533215),35342308,53160696,21788412,26600700]⟩,⟨[fr0,fr1,fr23,fr3,fr38,fr26,fr6,fr41,fr34,fr11,fr27,fr28,fr29,fr30,fr36,fr42,fr43],[28,4018532,11497248,189094240,6705294,2800,560,39669208,85550066,328269700,(-68232533),4667852,7021224,704052,40233634,53051526,3513300]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr33,fr8,fr9,fr35,fr10,fr11,fr27,fr28,fr29,fr30,fr44],[212,30426028,87050592,470105448,21200,4240,2081172588,343110128,43910780,1479207768,669691604,595371056,(-599723215),35342308,53160696,46883412,26600700]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr33,fr8,fr9,fr35,fr10,fr11,fr27,fr28,fr29,fr30,fr45],[212,30426028,87050592,866606448,21200,4240,1830222588,343110128,104138780,1112820768,699805604,946701056,(-569609215),35342308,53160696,31826412,26600700]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr25,fr26,fr6,fr7,fr46,fr9,fr10,fr11,fr27,fr28,fr29,fr31],[1548,222167412,635633568,7785637632,30702032128,864967648,154800,30960,80247688,169036728,3931513668,5999522420,22273013424,(-3482018585),258065532,388173384,139186184]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr25,fr26,fr6,fr47,fr35,fr10,fr11,fr27,fr28,fr29,fr48,fr31],[108,15500052,44346528,845909792,2442201868,26499764,10800,2160,109013236,379878552,117905652,1760250768,(-277318129),18004572,27081864,5797312,9710664]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr26,fr6,fr33,fr8,fr9,fr35,fr10,fr27,fr28,fr29,fr48,fr37],[4,574076,1642464,1126776,32154440,400,80,45789304,6473776,4366876,37968128,14404876,(-20575423),666836,1003032,334600,50808304]⟩,⟨[fr0,fr1,fr23,fr24,fr2,fr3,fr38,fr26,fr6,fr33,fr34,fr11,fr27,fr28,fr29,fr36,fr39],[4,574076,1642464,8183024,4224312,44876728,4366876,400,80,5019000,12221438,60846304,(-9546347),666836,1003032,5747662,501900]⟩,⟨[fr0,fr1,fr23,fr49,fr2,fr3,fr26,fr6,fr33,fr8,fr9,fr10,fr11,fr27,fr28,fr29,fr40],[4,574076,1642464,7526100,14262312,23496480,400,80,15057000,6473776,24442876,24442876,20694304,(-9546347),666836,1003032,501900]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr25,fr26,fr6,fr41,fr34,fr11,fr27,fr28,fr29,fr36,fr42,fr43],[4,574076,1642464,4219512,24810328,4800,400,80,6869176,12221438,45794104,(-9546347),666836,1003032,5747662,7526100,501900]⟩,⟨[fr0,fr1,fr23,fr38,fr26,fr6,fr41,fr34,fr27,fr28,fr29,fr48,fr36,fr44,fr50,fr51,fr52],[3228,463279332,1325468448,11910083980,322800,64560,41147496200,9862700466,(-10407443549),538136652,809446824,568747328,4638363234,106640124,1109455632,53889749160,52527401568]⟩,⟨[fr0,fr1,fr23,fr32,fr26,fr6,fr33,fr34,fr27,fr28,fr29,fr36,fr44,fr50,fr51,fr53,fr54],[16,2296304,6569856,52194934,1600,320,220700720,48885752,(-45696978),2667344,4012128,22990648,2758759,1502318,214916586,42596324,206897325]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr34,fr35,fr11,fr27,fr28,fr29,fr48,fr36,fr44,fr50,fr55],[540,77500260,221732640,17995741086,54000,10800,1649894130,9180311166,8915221860,(-1772228455),90022860,135409320,97771504,775934370,18332157,194465826,11227726031]⟩,⟨[fr0,fr1,fr23,fr26,fr6,fr33,fr34,fr11,fr27,fr28,fr29,fr48,fr36,fr44,fr69,fr70,fr54],[1500,215278500,615924000,150000,30000,6030083160,4583039250,12520852500,(-2836376455),250063500,376137000,65233054,2155373250,48629079,83467680,3118252650,7599629335]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr34,fr35,fr11,fr27,fr28,fr29,fr48,fr36,fr44,fr55,fr53],[36,5166684,14782176,639366396,3600,720,109992942,166910076,536728620,(-72533123),6001524,9027288,2676800,51728958,501900,222977176,129643884]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr33,fr8,fr9,fr35,fr10,fr11,fr27,fr28,fr29,fr45,fr78],[8,1148152,3284928,53719572,800,160,70266000,12947552,8733752,23377788,28809752,53139020,(-27049297),1333672,2006064,1003800,31826412]⟩,⟨[fr0,fr1,fr23,fr3,fr26,fr6,fr8,fr9,fr10,fr27,fr28,fr29,fr48,fr45,fr79,fr80,fr67],[55740,7999749060,22887735840,463475220960,5574000,1114800,90212068560,1053413501700,697012489380,(-53405190265),9292359660,13977250920,7596021032,6768018952,613295160080,22336148000,359821011160]⟩,⟨[fr0,fr1,fr23,fr49,fr26,fr6,fr34,fr35,fr11,fr27,fr28,fr29,fr48,fr36,fr79,fr80,fr70],[240,34444560,98547840,1181176384,24000,4800,733286280,7279272,1999696764,(-188366071),40010160,60181920,24442876,344859720,1310814036,13100628,366643140]⟩,⟨[fr0,fr1,fr23,fr2,fr3,fr26,fr6,fr8,fr9,fr10,fr27,fr28,fr29,fr48,fr45,fr79,fr67],[1940,278426860,796595040,22336148000,19016185760,194000,38800,3139781360,39548662700,25701728780,(-1097369715),323415460,486470520,64015192,147398712,12850130480,9357681960]⟩,⟨[fr0,fr1,fr23,fr26,fr6,fr8,fr9,fr35,fr10,fr27,fr28,fr29,fr48,fr79,fr70,fr81,fr82],[412,59129828,169173792,41200,8240,666798928,1019645332,3340860080,1768630780,898345567,68684108,103312296,114661096,10045093072,1719916440,240591888,6130680312]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr25,fr26,fr7,fr8,fr46,fr9,fr10,fr11,fr27,fr28,fr16,fr17],[172,24685268,70625952,363353208,2519394432,40361112,17200,2802288,278372368,40361112,728154772,889599220,1805822416,(-275398145),28673948,3440,43130376]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr26,fr6,fr7,fr86,fr34,fr35,fr87,fr88,fr89,fr90,fr91,fr30],[4,574076,1642464,442209380,418382842,400,80,1003800,11495324,6473776,485160722,12221438,152946684,(-28970223),666836,1003032,12221438]⟩,⟨[fr0,fr1,fr23,fr3,fr25,fr26,fr6,fr46,fr9,fr35,fr10,fr11,fr88,fr89,fr90,fr91,fr31],[36,5166684,14782176,267897928,21981752,3600,720,5797312,76500748,80247688,132058876,262266704,278105056,(-84709627),6001524,9027288,3236888]⟩,⟨[fr0,fr1,fr23,fr3,fr25,fr26,fr6,fr34,fr47,fr35,fr10,fr11,fr88,fr89,fr90,fr91,fr48],[4,574076,1642464,30309516,4098476,400,80,6473776,920524,10832688,4366876,38300216,12508088,(-7873347),666836,1003032,334600]⟩,⟨[fr0,fr1,fr23,fr24,fr3,fr26,fr6,fr46,fr86,fr93,fr35,fr10,fr11,fr87,fr94,fr95,fr91],[12,1722228,4927392,83260762,218057140,1200,240,583734,35823612,809222,77999956,23607840,146587572,583734,22841729,2000508,3009096]⟩,⟨[fr105,fr23,fr49,fr2,fr32,fr71,fr5,fr6,fr7,fr8,fr9,fr97,fr106,fr107,fr108,fr109,fr104],[1,410616,13793145,19913184,16085714,152089,152189,20,250950,1618444,1115790,7226509,143519,8021986,166709,6262908,250758]⟩,⟨[fr105,fr23,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr9,fr110,fr106,fr107,fr108,fr109,fr111,fr91],[12,4927392,165517740,17023604,30731104,30732304,240,3011400,19421328,4075796,77404424,1722228,154075904,2000508,104060932,4217413,3009096]⟩,⟨[fr105,fr23,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr9,fr110,fr106,fr107,fr27,fr95,fr91,fr109],[12,4927392,165517740,17023604,30731104,30732304,240,3011400,19421328,4075796,77404424,1722228,154075904,1784111,2000508,3009096,104060932]⟩,⟨[fr105,fr23,fr49,fr2,fr32,fr71,fr5,fr6,fr7,fr34,fr110,fr27,fr95,fr126,fr109,fr127,fr91],[12,4927392,165517740,59942056,42918452,30731104,30732304,240,3011400,19421328,34485972,1784111,2000508,154075904,104060932,(-1722228),3009096]⟩]
private theorem frk11:FQ.allOk 16 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr105,fr23,fr49,fr2,fr32,fr71,fr5,fr6,fr7,fr34,fr110,fr27,fr95,fr109,fr128,fr129,fr91],[12,4927392,165517740,59942056,42918452,30731104,30732304,240,3011400,19421328,34485972,1784111,2000508,104060932,(-153501828),574076,3009096]⟩,⟨[fr105,fr23,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr9,fr110,fr27,fr95,fr109,fr130,fr131,fr91],[12,4927392,165517740,17023604,30731104,30732304,240,3011400,19421328,4075796,77404424,1784111,2000508,104060932,152353676,1722228,3009096]⟩,⟨[fr105,fr49,fr2,fr32,fr71,fr5,fr6,fr7,fr34,fr110,fr106,fr138,fr139,fr140,fr141,fr13,fr91],[12,115502768,164002988,42918452,30731104,30732304,240,3011400,19421328,34485972,1722228,54045960,50014972,4217413,2000508,4927392,3009096]⟩,⟨[fr105,fr1,fr3,fr71,fr5,fr6,fr7,fr8,fr9,fr168,fr148,fr169,fr155,fr162,fr156,fr170,fr171],[1,143519,14035234,7682326,7682426,20,250950,1618444,7682426,13793145,(-4526697),4647349,410616,166709,250758,15364202,19066969]⟩,⟨[fr105,fr1,fr49,fr5,fr6,fr7,fr8,fr41,fr148,fr149,fr169,fr155,fr162,fr156,fr51,fr76,fr172],[3,430557,15364202,300,60,752850,4855332,26015233,(-13581441),7682776,13942047,1231848,500127,752274,19351106,18332157,30271134]⟩,⟨[fr105,fr1,fr49,fr26,fr6,fr7,fr97,fr148,fr169,fr155,fr162,fr156,fr51,fr170,fr173,fr174,fr175],[1,143519,13793145,100,20,250950,11662635,3155729,4647349,410616,166709,250758,16694470,3979559,5551916,1618444,6110719]⟩,⟨[fr105,fr1,fr49,fr2,fr26,fr6,fr7,fr41,fr34,fr168,fr148,fr169,fr155,fr162,fr156,fr51,fr176],[1,143519,7682426,14899523,100,20,250950,3236888,1618444,2873831,3155729,4647349,410616,166709,250758,16694470,7683076]⟩,⟨[fr105,fr1,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr149,fr169,fr155,fr162,fr156,fr177,fr76,fr182],[6,861114,30728404,60542268,13581441,13582041,120,1505700,9710664,1784111,27884094,2463696,1000254,1504548,38702212,36664314,52030466]⟩,⟨[fr105,fr1,fr23,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr169,fr223,fr224,fr17,fr76,fr225,fr51],[12,1722228,4927392,165517740,121084536,30731104,30732304,240,3011400,19421328,55768188,1784111,2000508,3009096,73328628,104060932,77404424]⟩,⟨[fr105,fr23,fr49,fr2,fr26,fr6,fr7,fr34,fr301,fr302,fr127,fr213,fr102,fr51,fr36,fr266,fr303],[10,4106160,57889886,146176250,1000,200,2509500,30553595,6311458,70284132,(-1435190),1667090,2507580,166944700,14369155,45273470,67418648]⟩,⟨[fr105,fr23,fr49,fr2,fr26,fr6,fr34,fr302,fr127,fr213,fr102,fr51,fr36,fr266,fr306,fr307,fr282],[2,821232,27586290,35546708,200,40,6110719,9007660,(-287038),333418,501516,33388940,2873831,9054694,18532896,6311458,501900]⟩]
private theorem frk12:FQ.allOk 16 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr23,fr2,fr3,fr38,fr26,fr6,fr8,fr9,fr64,fr10,fr11,fr27,fr28,fr29,fr44,fr65],[4,574076,1642464,49395312,38548680,42663900,400,80,6473776,79647076,40152000,52044976,618304,(-9546347),666836,1003032,501900,40152000]⟩,⟨[fr0,fr1,fr23,fr2,fr26,fr6,fr8,fr66,fr41,fr9,fr10,fr11,fr27,fr28,fr29,fr44,fr67,fr68],[4,574076,1642464,6731412,400,80,6473776,21331950,19274340,41098396,32770636,618304,(-9546347),666836,1003032,501900,40152000,21331950]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr8,fr9,fr47,fr114,fr115,fr116,fr108,fr117,fr104],[20,8212320,275862900,97746628,113801468,85905484,85907484,400,5019000,32368880,189968416,104060932,2870380,118045264,5299307,3334180,104060932,5015160]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr9,fr34,fr47,fr114,fr115,fr27,fr95,fr91,fr117],[20,8212320,275862900,97746628,113801468,85905484,85907484,400,5019000,254706176,32368880,104060932,2870380,118045264,20317007,3334180,5015160,104060932]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr8,fr9,fr47,fr27,fr95,fr132,fr117,fr133,fr91],[20,8212320,275862900,97746628,113801468,85905484,85907484,400,5019000,32368880,189968416,104060932,20317007,3334180,118045264,104060932,(-2870380),5015160]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr8,fr9,fr47,fr27,fr95,fr117,fr134,fr135,fr91],[60,24636960,827588700,293239884,341404404,257716452,257722452,1200,15057000,97106640,569905248,312182796,60951021,10002540,312182796,(-351265412),2870380,15045480]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr25,fr71,fr5,fr6,fr7,fr34,fr47,fr27,fr95,fr117,fr136,fr131,fr91],[60,24636960,827588700,293239884,86698228,254706176,257716452,257722452,1200,15057000,97106640,57476620,60951021,10002540,312182796,345524652,8611140,15045480]⟩,⟨[fr113,fr23,fr49,fr2,fr32,fr26,fr6,fr46,fr34,fr110,fr47,fr114,fr142,fr139,fr143,fr141,fr94,fr91],[4,1642464,51756424,97265772,57290156,400,80,1003800,6473776,8483924,1003800,574076,18015320,2412356,42777904,666836,8535455,1003032]⟩,⟨[fr113,fr23,fr49,fr2,fr32,fr26,fr6,fr46,fr34,fr110,fr47,fr114,fr142,fr139,fr143,fr145,fr28,fr91],[4,1642464,51756424,97265772,57290156,400,80,1003800,6473776,8483924,1003800,574076,18015320,2412356,42777904,6534947,666836,1003032]⟩,⟨[fr113,fr23,fr49,fr2,fr32,fr26,fr6,fr46,fr34,fr110,fr47,fr114,fr142,fr139,fr143,fr147,fr95,fr91],[4,1642464,51756424,97265772,57290156,400,80,1003800,6473776,8483924,1003800,574076,18015320,2412356,42777904,6534947,666836,1003032]⟩,⟨[fr105,fr1,fr49,fr2,fr5,fr6,fr7,fr8,fr9,fr110,fr107,fr148,fr149,fr13,fr157,fr150,fr158,fr153],[6,861114,82758870,8511802,600,120,1505700,9710664,2037898,38702212,76176838,(-27162882),15365552,2463696,26015233,1000254,26015233,1504548]⟩,⟨[fr105,fr1,fr49,fr2,fr5,fr6,fr7,fr8,fr9,fr110,fr107,fr148,fr149,fr13,fr150,fr158,fr157,fr153],[6,861114,82758870,8511802,600,120,1505700,9710664,2037898,38702212,76176838,(-27162882),15365552,2463696,1000254,26015233,26015233,1504548]⟩,⟨[fr105,fr1,fr49,fr2,fr5,fr6,fr7,fr8,fr9,fr110,fr107,fr148,fr149,fr161,fr154,fr159,fr158,fr17],[6,861114,82758870,8511802,600,120,1505700,9710664,2037898,38702212,76176838,(-27162882),15365552,26015233,2463696,1000254,26015233,1504548]⟩,⟨[fr105,fr1,fr49,fr2,fr5,fr6,fr7,fr8,fr9,fr110,fr107,fr148,fr149,fr154,fr159,fr158,fr161,fr17],[6,861114,82758870,8511802,600,120,1505700,9710664,2037898,38702212,76176838,(-27162882),15365552,2463696,1000254,26015233,26015233,1504548]⟩,⟨[fr105,fr1,fr49,fr2,fr5,fr6,fr7,fr8,fr9,fr110,fr107,fr148,fr149,fr154,fr162,fr158,fr164,fr17],[6,861114,82758870,8511802,600,120,1505700,9710664,2037898,38702212,76176838,(-27162882),15365552,2463696,1000254,26015233,26015233,1504548]⟩,⟨[fr105,fr1,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr149,fr169,fr155,fr162,fr158,fr156,fr177,fr76,fr178],[6,861114,82758870,8511802,13581441,13582041,120,1505700,9710664,1784111,27884094,2463696,1000254,26015233,1504548,38702212,36664314,26015233]⟩,⟨[fr113,fr1,fr49,fr3,fr71,fr5,fr6,fr7,fr34,fr47,fr115,fr201,fr202,fr203,fr89,fr13,fr204,fr91],[84,12055596,794328792,183031452,740511904,11929528,1680,21079800,135949296,80467268,499147996,364295388,38533708,(-444762656),93038171,34491744,14003556,21063672]⟩,⟨[fr113,fr1,fr23,fr49,fr2,fr3,fr25,fr71,fr6,fr7,fr8,fr115,fr201,fr203,fr209,fr210,fr153,fr76],[20,2870380,8212320,189955416,11839144,9740536,18153448,171812968,400,5019000,32368880,115174884,85907484,(-104060932),20317007,3334180,5015160,122214380]⟩,⟨[fr113,fr1,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr86,fr115,fr203,fr209,fr210,fr153,fr174,fr211],[20,2870380,8212320,275862900,97746628,9740536,85905484,85907484,400,5019000,122214380,115174884,(-104060932),20317007,3334180,5015160,32368880,104060932]⟩,⟨[fr113,fr1,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr34,fr47,fr115,fr201,fr203,fr212,fr13,fr213,fr102],[60,8611140,572882524,38533708,86698228,512422628,3016276,1200,15057000,97106640,57476620,345524652,254706176,(-312182796),60951021,24636960,10002540,15045480]⟩,⟨[fr113,fr1,fr23,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr115,fr203,fr223,fr224,fr17,fr76,fr177,fr226],[20,2870380,8212320,275862900,97746628,85905484,85907484,400,5019000,32368880,115174884,(-104060932),20317007,3334180,5015160,122214380,(-9740536),(-104060932)]⟩,⟨[fr113,fr1,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr86,fr115,fr203,fr223,fr224,fr17,fr174,fr211],[20,2870380,8212320,275862900,97746628,9740536,85905484,85907484,400,5019000,122214380,115174884,(-104060932),20317007,3334180,5015160,32368880,104060932]⟩]
private theorem frk13:FQ.allOk 17 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr113,fr1,fr49,fr25,fr26,fr6,fr7,fr46,fr47,fr227,fr203,fr167,fr228,fr13,fr28,fr29,fr51,fr31],[4428,635502132,35411444084,3571910584,442800,88560,438831378,274237998,7692297164,23399677858,61199749944,49379249828,(-9541621365),1818207648,738187452,1110356424,66230815996,398137224]⟩,⟨[fr113,fr1,fr49,fr3,fr32,fr26,fr6,fr34,fr203,fr167,fr228,fr13,fr28,fr29,fr36,fr229,fr230,fr231],[20,2870380,949829080,982622696,1316512096,2000,400,61107190,1072056460,2237059900,(-420727015),8212320,3334180,5015160,28738310,673966180,39809028,74599056]⟩,⟨[fr113,fr1,fr25,fr6,fr34,fr227,fr203,fr167,fr228,fr13,fr28,fr29,fr51,fr36,fr232,fr230,fr233,fr171],[12,1722228,59115980,240,36664314,15483076,77407580,148651044,(-28639041),4927392,2000508,3009096,125316308,17242986,75017332,1505700,1200,46441844]⟩,⟨[fr113,fr1,fr49,fr25,fr6,fr34,fr227,fr203,fr167,fr228,fr13,fr28,fr29,fr51,fr36,fr234,fr233,fr172],[4,574076,40854666,12221438,80,12221438,14317914,30732304,22782348,(-4527347),1642464,666836,1003032,66777880,5747662,1003800,400,28140074]⟩,⟨[fr113,fr1,fr49,fr25,fr26,fr6,fr34,fr227,fr203,fr167,fr228,fr13,fr28,fr29,fr51,fr36,fr234,fr235],[4,574076,40854666,12221438,28140074,80,12221438,14317914,30732304,22782348,(-4527347),1642464,666836,1003032,66777880,5747662,1003800,28139674]⟩,⟨[fr113,fr1,fr49,fr2,fr26,fr6,fr34,fr227,fr243,fr167,fr228,fr13,fr28,fr29,fr51,fr36,fr244,fr245],[20,2870380,163504608,21121560,2000,400,61107190,8365000,60846304,302872196,(-47731735),8212320,3334180,5015160,384079400,28738310,2509500,82680684]⟩,⟨[fr113,fr1,fr32,fr26,fr6,fr34,fr246,fr227,fr203,fr167,fr228,fr13,fr28,fr29,fr51,fr36,fr247,fr248],[4,574076,27102792,400,80,12221438,37634648,38250352,105365180,76318348,(-14565347),1642464,666836,1003032,2040440,5747662,14404876,1003800]⟩,⟨[fr113,fr1,fr49,fr2,fr26,fr6,fr8,fr203,fr249,fr167,fr228,fr13,fr28,fr29,fr177,fr226,fr76,fr230],[4,574076,55172580,14685788,400,80,6473776,15480476,35327828,49550348,(-9546347),1642464,666836,1003032,(-74533432),10461476,24442876,501900]⟩,⟨[fr113,fr1,fr23,fr49,fr26,fr6,fr46,fr110,fr47,fr246,fr227,fr203,fr249,fr167,fr147,fr90,fr31,fr91],[324,46500156,133039584,3768433752,32400,6480,52175808,641638416,348971540,873364964,1376074424,3977087500,886258340,3955618380,762386643,54013716,29131992,81245592]⟩,⟨[fr113,fr1,fr23,fr49,fr3,fr25,fr26,fr6,fr34,fr203,fr249,fr167,fr147,fr90,fr36,fr232,fr230,fr91],[4,574076,1642464,25801004,30476068,4224312,400,80,12221438,15480476,20642040,49550348,9546347,666836,5747662,14685788,501900,1003032]⟩,⟨[fr113,fr1,fr23,fr32,fr26,fr6,fr34,fr246,fr227,fr203,fr167,fr147,fr90,fr36,fr247,fr258,fr248,fr91],[12,1722228,4927392,79267936,1200,240,36664314,119025264,114751056,316095540,228955044,43696041,2000508,17242986,43214628,2040440,3011400,3009096]⟩,⟨[fr113,fr1,fr23,fr49,fr26,fr6,fr34,fr246,fr227,fr203,fr167,fr147,fr90,fr36,fr247,fr258,fr248,fr91],[12,1722228,4927392,79267936,1200,240,36664314,198293200,114751056,316095540,228955044,43696041,2000508,17242986,43214628,2040440,3011400,3009096]⟩,⟨[fr113,fr1,fr23,fr49,fr26,fr6,fr46,fr110,fr47,fr246,fr227,fr203,fr249,fr167,fr95,fr260,fr31,fr91],[324,46500156,133039584,3768433752,32400,6480,52175808,641638416,348971540,873364964,1376074424,3977087500,886258340,3955618380,54013716,762386643,29131992,81245592]⟩,⟨[fr113,fr1,fr23,fr49,fr3,fr25,fr26,fr6,fr34,fr203,fr249,fr167,fr95,fr260,fr36,fr232,fr230,fr91],[4,574076,1642464,25801004,30476068,4224312,400,80,12221438,15480476,20642040,49550348,666836,9546347,5747662,14685788,501900,1003032]⟩,⟨[fr113,fr1,fr23,fr49,fr2,fr25,fr26,fr6,fr34,fr227,fr203,fr167,fr95,fr260,fr36,fr244,fr51,fr91],[4,574076,1642464,52565666,2040874,2183438,400,80,12221438,22682914,60846304,49550348,666836,9546347,5747662,501900,76815880,1003032]⟩,⟨[fr113,fr1,fr23,fr49,fr26,fr6,fr34,fr246,fr227,fr203,fr167,fr95,fr260,fr36,fr247,fr258,fr248,fr91],[12,1722228,4927392,79267936,1200,240,36664314,198293200,114751056,316095540,228955044,2000508,43696041,17242986,43214628,2040440,3011400,3009096]⟩,⟨[fr113,fr1,fr23,fr32,fr26,fr6,fr34,fr246,fr227,fr203,fr167,fr95,fr260,fr36,fr247,fr258,fr248,fr91],[12,1722228,4927392,79267936,1200,240,36664314,119025264,114751056,316095540,228955044,2000508,43696041,17242986,43214628,2040440,3011400,3009096]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr34,fr47,fr201,fr203,fr261,fr133,fr213,fr102,fr262],[60,24636960,572882524,38533708,86698228,512422628,3016276,1200,15057000,97106640,57476620,254706176,(-312182796),(-354135792),(-8611140),10002540,15045480,60951021]⟩,⟨[fr113,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr34,fr47,fr201,fr203,fr261,fr133,fr213,fr102,fr263,fr13],[60,572882524,38533708,86698228,512422628,3016276,1200,15057000,97106640,57476620,254706176,(-312182796),(-354135792),(-8611140),10002540,15045480,60951021,24636960]⟩,⟨[fr113,fr23,fr49,fr25,fr26,fr6,fr7,fr47,fr227,fr203,fr261,fr133,fr213,fr102,fr51,fr264,fr31,fr265],[216,88693056,1602531192,187617004,21600,4320,34783872,375234008,1279681488,3373300092,2600701512,(-31000104),36009144,54163728,3230771512,575809017,19421328,548475996]⟩,⟨[fr113,fr23,fr49,fr2,fr25,fr26,fr6,fr7,fr47,fr227,fr203,fr261,fr133,fr213,fr102,fr51,fr31,fr266],[54,22173264,592569137,575809017,46904251,5400,1080,8695968,93808502,127984033,267516006,266302700,(-7750026),9002286,13540932,807692878,4855332,438690018]⟩,⟨[fr113,fr23,fr26,fr6,fr7,fr34,fr203,fr261,fr133,fr213,fr102,fr51,fr264,fr36,fr229,fr232,fr265,fr279],[8,3284928,800,160,2007600,24442876,27024668,90079976,(-1148152),1333672,2006064,62462344,26178481,11495324,31841672,71093416,68495148,75910420]⟩,⟨[fr113,fr23,fr49,fr26,fr6,fr34,fr203,fr261,fr133,fr213,fr102,fr51,fr264,fr36,fr232,fr230,fr266,fr280],[164,67341024,1866808252,16400,3280,501078958,797529604,2333687328,(-23537116),27340276,41124312,2540259316,119405953,235654142,197633764,59989584,2664444456,78823368]⟩,⟨[fr113,fr23,fr49,fr2,fr25,fr26,fr6,fr34,fr261,fr133,fr213,fr102,fr51,fr36,fr232,fr281,fr266,fr282],[2,821232,9053394,22923792,6311458,200,40,6110719,9007660,(-287038),333418,501516,27077482,2873831,6311458,5909980,9054694,501900]⟩,⟨[fr113,fr23,fr49,fr2,fr26,fr6,fr34,fr227,fr203,fr261,fr133,fr213,fr102,fr51,fr36,fr266,fr308,fr309],[2,821232,21408658,17013812,200,40,6110719,6177632,18532896,21362924,(-287038),333418,501516,33388940,2873831,9054694,501900,12221438]⟩,⟨[fr113,fr23,fr32,fr26,fr6,fr34,fr246,fr227,fr203,fr261,fr133,fr213,fr102,fr51,fr264,fr36,fr247,fr248],[4,1642464,27102792,400,80,12221438,37634648,38250352,105365180,75744272,(-574076),666836,1003032,2040440,14565347,5747662,14404876,1003800]⟩,⟨[fr113,fr23,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr203,fr261,fr133,fr213,fr102,fr177,fr226,fr76,fr262],[20,8212320,275862900,97746628,85905484,85907484,400,5019000,32368880,(-104060932),(-118045264),(-2870380),3334180,5015160,(-9740536),(-104060932),122214380,20317007]⟩,⟨[fr113,fr49,fr2,fr71,fr5,fr6,fr7,fr8,fr203,fr261,fr133,fr213,fr102,fr177,fr226,fr76,fr263,fr13],[20,275862900,97746628,85905484,85907484,400,5019000,32368880,(-104060932),(-118045264),(-2870380),3334180,5015160,(-9740536),(-104060932),122214380,20317007,8212320]⟩,⟨[fr113,fr23,fr49,fr2,fr26,fr6,fr8,fr203,fr249,fr261,fr133,fr213,fr102,fr177,fr226,fr76,fr264,fr230],[4,1642464,55172580,14685788,400,80,6473776,15480476,35327828,48976272,(-574076),666836,1003032,(-74533432),10461476,24442876,9546347,501900]⟩,⟨[fr113,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr34,fr47,fr201,fr203,fr134,fr135,fr213,fr102,fr310],[60,24636960,572882524,38533708,86698228,512422628,3016276,1200,15057000,97106640,57476620,254706176,(-312182796),(-351265412),2870380,10002540,15045480,60951021]⟩,⟨[fr113,fr49,fr2,fr3,fr71,fr6,fr7,fr34,fr47,fr227,fr201,fr203,fr134,fr135,fr213,fr102,fr311,fr13],[36,342523004,26739756,37540812,302024280,720,9034200,58263984,34485972,3016276,151013940,(-176451084),(-201107164),1722228,6001524,9027288,34760847,14782176]⟩,⟨[fr113,fr23,fr49,fr26,fr6,fr7,fr46,fr34,fr47,fr246,fr227,fr203,fr249,fr134,fr135,fr213,fr102,fr312],[204,83765664,2428162072,20400,4080,2656596,48537204,330162576,195420508,175566364,512668668,1391122700,758671252,1660111340,9759292,34008636,51154632,327969105]⟩]
private theorem frk14:FQ.allOk 17 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr113,fr23,fr49,fr2,fr71,fr6,fr7,fr9,fr34,fr47,fr227,fr201,fr203,fr249,fr136,fr131,fr213,fr102],[42,17245872,447425798,187156866,190144374,840,10539900,18770406,67974648,46490436,36812005,95074287,(-31128708),68595039,14316778,6027798,7001778,10531836]⟩]
private theorem frk15:FQ.allOk 17 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr118,fr23,fr49,fr2,fr3,fr71,fr5,fr6,fr7,fr34,fr47,fr119,fr120,fr121,fr122,fr116,fr108,fr123,fr91],[60,24636960,827588700,293239884,86698228,257716452,257722452,1200,15057000,97106640,57476620,254706176,254706176,8611140,354135792,30943401,10002540,312182796,15045480]⟩,⟨[fr113,fr1,fr49,fr2,fr3,fr25,fr5,fr6,fr7,fr34,fr47,fr115,fr148,fr149,fr13,fr150,fr151,fr152,fr153],[60,8611140,827588700,293239884,86698228,254706176,6000,1200,15057000,97106640,57476620,345524652,(-271628820),257716452,24636960,10002540,78045699,78045699,15045480]⟩,⟨[fr113,fr1,fr49,fr2,fr3,fr25,fr5,fr6,fr7,fr34,fr47,fr115,fr148,fr149,fr154,fr159,fr151,fr160,fr17],[60,8611140,827588700,293239884,86698228,254706176,6000,1200,15057000,97106640,57476620,345524652,(-271628820),257716452,24636960,10002540,78045699,78045699,15045480]⟩,⟨[fr113,fr1,fr49,fr2,fr3,fr25,fr5,fr6,fr7,fr34,fr47,fr115,fr148,fr149,fr154,fr162,fr151,fr163,fr17],[60,8611140,827588700,293239884,86698228,254706176,6000,1200,15057000,97106640,57476620,345524652,(-271628820),257716452,24636960,10002540,78045699,78045699,15045480]⟩,⟨[fr113,fr1,fr49,fr2,fr3,fr25,fr5,fr6,fr7,fr34,fr47,fr115,fr148,fr149,fr163,fr154,fr162,fr151,fr17],[60,8611140,827588700,293239884,86698228,254706176,6000,1200,15057000,97106640,57476620,345524652,(-271628820),257716452,78045699,24636960,10002540,78045699,15045480]⟩,⟨[fr113,fr1,fr49,fr2,fr5,fr6,fr7,fr41,fr9,fr34,fr47,fr148,fr149,fr165,fr166,fr167,fr162,fr151,fr156],[3,430557,27503451,25343742,300,60,752850,13875984,6160683,4855332,4927392,(-13581441),9325240,3926929,1231848,4087263,500127,1231848,752274]⟩,⟨[fr105,fr49,fr2,fr5,fr6,fr7,fr34,fr110,fr168,fr106,fr148,fr149,fr165,fr189,fr126,fr190,fr191,fr158,fr192],[3,33261520,13679665,300,60,752850,4855332,503578,8117915,430557,(-13581441),7682776,9423764,1231848,3435618,752274,500127,2736396,1500381]⟩,⟨[fr118,fr1,fr23,fr49,fr2,fr26,fr6,fr34,fr119,fr120,fr255,fr256,fr257,fr147,fr90,fr36,fr244,fr51,fr91],[4,574076,1642464,52565666,2040874,400,80,12221438,2183438,2183438,22682914,60846304,49550348,9546347,666836,5747662,501900,76815880,1003032]⟩]
private theorem frk16:FQ.allOk 18 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr113,fr49,fr2,fr3,fr25,fr5,fr6,fr7,fr34,fr47,fr114,fr148,fr149,fr13,fr166,fr132,fr183,fr184,fr151,fr185],[60,827588700,293239884,86698228,254706176,6000,1200,15057000,97106640,57476620,8611140,(-271628820),257716452,6689841,17947119,354135792,15045480,10002540,48038079,30007620]⟩,⟨[fr113,fr49,fr2,fr25,fr5,fr6,fr7,fr41,fr9,fr34,fr47,fr114,fr148,fr149,fr166,fr132,fr183,fr184,fr151,fr186],[3,36607604,16324788,6188590,300,60,752850,4771831,5649489,4855332,4756994,430557,(-13581441),11331304,1231848,14381202,752274,500127,2736396,1500381]⟩,⟨[fr113,fr49,fr2,fr25,fr5,fr6,fr7,fr41,fr9,fr34,fr47,fr114,fr148,fr149,fr187,fr132,fr183,fr184,fr188,fr185],[3,36588158,16333122,6149698,300,60,752850,4791277,5716161,4855332,4779218,430557,(-13581441),11325748,1231848,14364534,752274,500127,1504548,2732229]⟩]
private theorem frk17:FQ.allOk 19 frc17=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG32_psi_0_63:MixRules62 .psi 32 ⟨17773454,17773354,-16694470,4527347,9266448,-13793195,-3155729,0,143519,50,250950,1618444,-4647349,20,410616,0,166709⟩ 250758:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Zero,TSpec62,psiSpec] at mix
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases compatibleZero67x0 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 0 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.so h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 1 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.so h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos un ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 1 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 3 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 5 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 6 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.floor un ezr erz z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.cz av ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 13 ζ h.q.hc h.q.hL h.q.hr h.bi h.cz re ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 14 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz h.limit ut z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 15 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ay ezr erz z0x0 z0x1 d0x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 1 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.oddLimit re un ezr erz z0x0 z0x1 d0x1 d2x3 d4x0 d5x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 16 ζ h.q.hc h.q.hL h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 ez z0x0 d1x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 17 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 2 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz re ut ez erz z0x0 z0x1 d0x1 d2x0 d5x0 d6x0
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 18 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x1 d2x3 d3x0
      ·rcases step53 p (87) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 19 ζ h.q.hc h.q.hL h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 20 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 22 ζ h.q.hc h.q.hL h.bi h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz z0x1 d0x1 d3x0 d6x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.ha h.bi h.pay.pos h.pay.pole.1 h.pay.floor un ezr erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 24 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x1 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 25 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor un ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.bi h.cz ut av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x0
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.so h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.so h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.so h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,psiSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 28 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 29 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av yn ya cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 30 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 3 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos un ut av cm hg z0x0 z0x1 d1x2 d2x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk11 31 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 1 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 4 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 5 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 6 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 2 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm gr her z0x0 z0x2 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 7 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 8 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 9 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm gr her hw z0x0 z0x1 d0x1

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
   simp only[TSpec62,psiSpec] at eqn2
   specialize eqn g0x0
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   obtain ⟨U67,nu,lmu,xmu,nuq,um67,ur67⟩:=sharedNear67 nu lmu xmu nuq nu2 lmu2 xmu2 nuq2
   have nu2:=nu
   have lmu2:=lmu
   have xmu2:=xmu
   have nuq2:=nuq
   rcases alignedNearPsi67 eqn eqn2 um67 ur67 (by decide) with ⟨⟨wax0,wax1⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2,wax3⟩,eqn2⟩|⟨⟨wax0,wax1,wax2⟩,eqn2⟩
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 10 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 11 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 12 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 13 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av hg hk hs wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 14 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hs wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 5 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos re un ut av hk hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 5 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos re un ut av hk hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 5 ζ h.q.hc h.q.he.2 h.q.hi h.so h.cz h.pay.pos re un ut av hk hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (0) with d4x0|d4x0
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 3 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax2 d2x2 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 4 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos h.pay.pole.1 re hk hs g0x0 wax0 wax2 d2x2 d3x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 5 ζ h.q.hc h.q.he.2 h.bi h.cz h.pay.pos uk hk g0x0 wax0 wax2 d2x2 d3x0 d4x0 d5x0 d5x1 d5x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 6 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pos re ut ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.so h.cz h.pay.pos ut av cm hk hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 1 ζ h.q.he.2 h.q.hi h.q.ha h.so h.cz h.pay.pos re un ut av cm hk hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk17 2 ζ h.q.he.2 h.q.hi h.q.ha h.so h.cz h.pay.pos re un ut av cm hk hs lmu g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 6 ζ h.q.he.2 h.q.hi h.so h.cz h.pay.pos ut uv ue cm hk hs rv lmu2 g0x0 y2 y d0x0 d1x0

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
   simp only[Main,TSpec62,psiSpec] at extra
   specialize one g0x0
   simp only[Main,Mode53.spec,gSpec45,pSpec45] at one
   rcases one with ⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1⟩|⟨wax0,wax1,wax2,wax3⟩|⟨wax0,wax1,wax2⟩|⟨wax0,wax1,wax2,_⟩|⟨wax0,wax1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 16 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 18 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d0x1 d1x1 d1x2
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 19 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (22) with d2x0|d2x0
     ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d2x0 d3x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 d0x2 d1x0 d3x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk13 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d1x1 d1x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 0 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz h.pay.pos h.pay.floor av lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1
     ·rcases step53 p (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x3 d3x0
      ·rcases step53 b (0) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 2 ζ h.q.hc h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x2 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 3 ζ h.q.hc h.q.he.2 h.q.ha h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 4 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
     ·rcases step53 r (21) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 h.q.ha hg lm d1x0 d2x1 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (10) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 h.q.he.2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 5 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x3 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 6 ζ h.q.hc h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x3
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 7 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 ie high.w2 d1x0 d1x1 d2x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 8 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk16 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut yn ya lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 10 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 11 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x2 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 12 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 15 ζ h.q.hc h.q.hL h.q.he.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 16 ζ h.q.hc h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x2 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 17 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 18 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases step53 k (45) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 19 ζ h.q.hL h.q.he.2 h.q.ha h.bi h.cz h.pay.pos av lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz h.pay.pos av lm high.eq g0x0 g0x1 y y2 d0x0 d2x1 d3x0
     ·rcases splitGap53 h.q.hp (by decide) (20) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d3x0
      ·rcases step53 k (45) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·rcases step53 r (42) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 h.q.ha high.eq g0x0 d2x1 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 1 high.eq g0x0 d1x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 21 ζ h.q.hL h.bi h.cz h.pay.pos ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x2 d4x0 d5x0
       ·rcases step53 p (34) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 22 ζ h.q.hL h.q.he.2 h.bi h.cz ut high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x2 d2x3 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.ha h.bi h.cz ut g0x0 g0x1 y y2 d0x0 d2x0 d2x2 d3x0 d4x0 d5x0
     ·rcases step53 k (45) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 d0x0 d1x0 d2x1 d3x0
      ·rcases step53 p (32) with d4x0|d4x0
       ·rcases step53 w (85) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d4x0 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (21) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.he.2 lm high.eq g0x0 d0x0 d2x1 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 9 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut high.w5 g0x0 g0x1 y y2 d0x0 d2x0 d3x0 d6x0
       ·rcases step53 r (42) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d2x1 d5x0
        ·rcases step53 w (85) with d6x0|d6x0
         ·rcases step53 p (34) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.he.2 high.eq g0x0 d0x0 d1x0 d2x2 d2x3 d3x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk12 10 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut g0x0 g0x1 y y2 d0x0 d2x0 d3x0 d5x0 d6x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 24 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut lm high.eq g0x0 g0x1 y y2 d0x0 d2x0 d3x0 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 25 ζ h.q.hL h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d2x0 d2x1 d2x3
   ·rcases hb2 g0x0 with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 26 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 27 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d1x1
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 28 ζ h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d0x5 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x0 d0x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 ie high.w2 d0x0 d0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 ie high.w2 d0x0 d0x1 d2x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 29 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 30 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av lm la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk14 31 ζ h.q.hL h.q.he.2 h.bi h.cz h.pay.pos h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk15 0 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos un ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
