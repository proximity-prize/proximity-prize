import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
set_option Elab.async false
section ProofsPointG32Psi63
set_option linter.all false
set_option Elab.async false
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
end ProofsPointG32Psi63

section ProofsPointG32Aux63
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def Bfr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17666459 (.sub (.v 0) (.v 1))) (.mul 17809038 (.v 1))) (.mul (-16728228) (.v 2))) (.mul 5583983 (.v 3))) (.mul 8237592 (.sub (.v 4) (.v 5)))) (.mul (-13820975) (.v 6))) (.mul (-952758) (.sub (.v 7) (.v 5)))) (.mul 3672310 (.v 8))) (.mul 251455 (.v 9))) (.mul 2111051 (.v 10))) (.mul 1864541 (.v 11))) (.mul 569401 (.v 12))) (.mul 70719 (.v 13))) (.mul 310753 (.v 14))) (.k 0)
private noncomputable def Bfr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def Bfr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def Bfr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def Bfr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def Bfr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def Bfr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def Bfr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def Bfr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def Bfr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def Bfr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def Bfr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def Bfr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def Bfr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def Bfr16:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def Bfr17:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)





private noncomputable def Bfr23:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def Bfr24:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def Bfr25:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def Bfr26:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def Bfr27:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def Bfr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 32)
private noncomputable def Bfr29:FQ.R:=.le (.mul (-4) (.k 32)) (.v 13)
private noncomputable def Bfr30:FQ.R:=.le (.mul (-4) (.k 32)) (.v 14)
private noncomputable def Bfr31:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def Bfr32:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def Bfr33:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def Bfr34:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def Bfr35:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def Bfr36:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def Bfr37:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def Bfr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr39:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def Bfr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def Bfr41:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def Bfr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr43:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def Bfr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def Bfr45:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def Bfr46:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr47:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def Bfr48:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def Bfr49:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def Bfr50:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def Bfr51:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def Bfr52:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def Bfr53:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 15) (.v 16))
private noncomputable def Bfr54:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def Bfr55:FQ.R:=.le (.v 4) (.k 0)
private noncomputable def Bfr56:FQ.R:=.le (.v 9) (.k 62)
private noncomputable def Bfr57:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def Bfr58:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def Bfr59:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 32)
private noncomputable def Bfr60:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 40 (.v 3))) (.mul 10 (.v 7))) (.k 2)) (.mul 3 (.add (.add (.v 6) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def Bfr61:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def Bfr62:FQ.R:=.le (.v 6) (.k 62)
private noncomputable def Bfr63:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def Bfr64:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def Bfr65:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def Bfr66:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def Bfr67:FQ.R:=.le (.add (.k 62) (.k 1)) (.v 9)
private noncomputable def Bfr68:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def Bfr69:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def Bfr70:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def Bfr71:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 7)
private noncomputable def Bfr72:FQ.R:=.le (.v 6) (.k 88)
private noncomputable def Bfr73:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def Bfr74:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def Bfr75:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def Bfr76:FQ.R:=.le (.add (.k 88) (.k 1)) (.v 9)
private noncomputable def Bfr77:FQ.R:=.le (.v 3) (.k 8)
private noncomputable def Bfr78:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 3)
private noncomputable def Bfr79:FQ.R:=.le (.v 9) (.k 88)
private noncomputable def Bfr80:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def Bfr81:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def Bfr82:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 32))
private noncomputable def Bfr83:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def Bfr84:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def Bfr85:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def Bfr86:FQ.R:=.le (.mul (-8) (.k 32)) (.v 13)

private noncomputable def Bfr88:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def Bfr89:FQ.R:=.le (.mul 3 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr90:FQ.R:=.le (.mul (-12) (.k 32)) (.v 13)

private noncomputable def Bfr92:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def Bfr93:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 32))
private noncomputable def Bfr94:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 3))
private noncomputable def Bfr95:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def Bfr96:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr97:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr98:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def Bfr99:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def Bfr100:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def Bfr101:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def Bfr102:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def Bfr103:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def Bfr104:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def Bfr105:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def Bfr106:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def Bfr107:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def Bfr108:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def Bfr109:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def Bfr110:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def Bfr111:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def Bfr112:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def Bfr113:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def Bfr114:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def Bfr115:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def Bfr116:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 32))
private noncomputable def Bfr117:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def Bfr118:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17666459 (.sub (.v 0) (.v 1))) (.mul 17809038 (.v 1))) (.mul (-16728228) (.v 2))) (.mul 5583983 (.v 3))) (.mul 8237592 (.sub (.v 4) (.v 5)))) (.mul (-13820975) (.v 6))) (.mul (-952758) (.sub (.v 7) (.v 5)))) (.mul 3672310 (.v 8))) (.mul 27642099 (.v 6))) (.mul 251455 (.v 9))) (.mul 2111051 (.v 10))) (.mul (-7575330) (.v 15))) (.mul 1864541 (.v 11))) (.mul 569401 (.v 12))) (.mul 70719 (.v 13))) (.mul 310753 (.v 14))) (.k 0)
private noncomputable def Bfr119:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def Bfr120:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 8)
private noncomputable def Bfr121:FQ.R:=.le (.k 32) (.v 15)
private noncomputable def Bfr122:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def Bfr123:FQ.R:=.le (.add (.mul (-12) (.k 32)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def Bfr124:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def Bfr125:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def Bfr127:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17666459 (.sub (.v 0) (.v 1))) (.mul 17809038 (.v 1))) (.mul (-16728228) (.v 2))) (.mul 5583983 (.v 3))) (.mul 8237592 (.sub (.v 4) (.v 5)))) (.mul (-13820975) (.v 6))) (.mul (-952758) (.sub (.v 7) (.v 5)))) (.mul 3672310 (.v 8))) (.mul 27642099 (.v 6))) (.mul 251455 (.v 9))) (.mul 2111051 (.v 10))) (.mul (-7575330) (.v 16))) (.mul 1864541 (.v 11))) (.mul 569401 (.v 12))) (.mul 70719 (.v 13))) (.mul 310753 (.v 14))) (.k 0)
private noncomputable def Bfr128:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 8)
private noncomputable def Bfr129:FQ.R:=.le (.k 32) (.v 16)
private noncomputable def Bfr130:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def Bfr131:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def Bfr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 17))
private noncomputable def Bfr133:FQ.R:=.le (.mul 2 (.add (.k 17) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr134:FQ.R:=.le (.mul 2 (.k 32)) (.v 0)
private noncomputable def Bfr135:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def Bfr136:FQ.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def Bfr137:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def Bfr138:FQ.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def Bfr139:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def Bfr140:FQ.R:=.le (.mul 4 (.k 32)) (.v 15)
private noncomputable def Bfr141:FQ.R:=.le (.mul 4 (.k 32)) (.v 8)
private noncomputable def Bfr142:FQ.R:=.le (.mul 2 (.k 32)) (.v 16)
private noncomputable def Bfr143:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def Bfr144:FQ.R:=.eq (.v 16) (.mul 3 (.k 32))
private noncomputable def Bfr145:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def Bfr146:FQ.R:=.le (.mul 4 (.k 32)) (.v 16)

private noncomputable def Bfr148:FQ.R:=.le (.mul 2 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr149:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 13)
private noncomputable def Bfr150:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def Bfr151:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def Bfr152:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def Bfr153:FQ.R:=.le (.v 7) (.v 4)

private noncomputable def Bfr155:FQ.R:=.le (.mul 5 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))

private noncomputable def Bfr157:FQ.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr158:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def Bfr159:FQ.R:=.le (.mul (-5) (.k 32)) (.v 13)
private noncomputable def Bfr160:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def Bfr161:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def Bfr162:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def Bfr163:FQ.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def Bfr164:FQ.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def Bfr165:FQ.R:=.le (.mul 3 (.k 32)) (.v 14)
private noncomputable def Bfr166:FQ.R:=.le (.mul 4 (.k 32)) (.v 12)
private noncomputable def Bfr167:FQ.R:=.le (.mul 15 (.k 32)) (.v 14)
private noncomputable def Bfr168:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def Bfr169:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def Bfr170:FQ.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def Bfr171:FQ.R:=.le (.v 17) (.mul 2 (.k 32))
private noncomputable def Bfr172:FQ.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def Bfr173:FQ.R:=.le (.mul 9 (.k 32)) (.v 13)
private noncomputable def Bfr174:FQ.R:=.le (.v 17) (.mul 3 (.k 32))
private noncomputable def Bfr175:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 12)

private noncomputable def Bfr177:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def Bfr178:FQ.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def Bfr179:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def Bfr180:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr181:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def Bfr182:FQ.R:=.eq (.v 15) (.k 32)
private noncomputable def Bfr183:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 7)
private noncomputable def Bfr184:FQ.R:=.le (.v 3) (.k 5)
private noncomputable def Bfr185:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 3)
private noncomputable def Bfr186:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def Bfr187:FQ.R:=.eq (.v 16) (.k 32)
private noncomputable def Bfr188:FQ.R:=.le (.sub (.v 18) (.k 32)) (.v 12)
private noncomputable def Bfr189:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def Bfr190:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def Bfr191:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def Bfr192:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def Bfr193:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def Bfr194:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 12)
private noncomputable def Bfr195:FQ.R:=.le (.add (.mul (-4) (.k 32)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def Bfr196:FQ.R:=.le (.add (.mul (-3) (.k 32)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def Bfr197:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def Bfr198:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 32))
private noncomputable def Bfr199:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def Bfr200:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def Bfr201:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def Bfr202:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def Bfr203:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def Bfr204:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def Bfr205:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def Bfr206:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 32))
private noncomputable def Bfr207:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 32))


private noncomputable def Bfr210:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def Bfr211:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def Bfr212:FQ.R:=.le (.mul (-9) (.k 32)) (.v 13)




private noncomputable def Bfr217:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def Bfr218:FQ.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def Bfr219:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def Bfr220:FQ.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def Bfr221:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def Bfr222:FQ.R:=.le (.k 32) (.v 8)
private noncomputable def Bfr223:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 4))
private noncomputable def Bfr224:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 32))
private noncomputable def Bfr225:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 10))
private noncomputable def Bfr226:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def Bfr227:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def Bfr228:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr229:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def Bfr230:FQ.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def Bfr231:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def Bfr232:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def Bfr233:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def Bfr234:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def Bfr235:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 5)) (.v 4)) (.v 1))
private noncomputable def Bfr236:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 32))
private noncomputable def Bfr237:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 11))
private noncomputable def Bfr238:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def Bfr239:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def Bfr240:FQ.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr241:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def Bfr242:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def Bfr243:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def Bfr244:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def Bfr245:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def Bfr246:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def Bfr247:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def Bfr248:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def Bfr249:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr250:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def Bfr251:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def Bfr252:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def Bfr253:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def Bfr254:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def Bfr255:FQ.R:=.eq (.v 8) (.k 32)
private noncomputable def Bfr256:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 32))
private noncomputable def Bfr257:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)))) (.mul 2 (.v 6))
private noncomputable def Bfr258:FQ.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def Bfr259:FQ.R:=.le (.v 6) (.k 79)
private noncomputable def Bfr260:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def Bfr261:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def Bfr262:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def Bfr263:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def Bfr264:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def Bfr265:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def Bfr266:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def Bfr267:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def Bfr268:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)

private noncomputable def Bfr270:FQ.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def Bfr271:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def Bfr272:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def Bfr273:FQ.R:=.eq (.v 16) (.mul 2 (.k 32))
private noncomputable def Bfr274:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 15))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr275:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 16))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr276:FQ.R:=.le (.mul (-2) (.k 32)) (.v 16)
private noncomputable def Bfr277:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 17))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr278:FQ.R:=.le (.mul (-2) (.k 32)) (.v 17)
private noncomputable def Bfr279:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def Bfr280:FQ.R:=.le (.v 9) (.k 87)
private noncomputable def Bfr281:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def Bfr282:FQ.R:=.le (.add (.k 87) (.k 1)) (.v 9)
private noncomputable def Bfr283:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 4)
private noncomputable def Bfr284:FQ.R:=.le (.k 2) (.v 1)
private noncomputable def Bfr285:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 0))
private noncomputable def Bfr286:FQ.R:=.le (.neg (.k 32)) (.v 15)
private noncomputable def Bfr287:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr288:FQ.R:=.le (.neg (.k 32)) (.v 17)
private noncomputable def Bfr289:FQ.R:=.le (.neg (.k 32)) (.v 16)
private noncomputable def Bfr290:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def Bfr291:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 50 (.v 6))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul (-6636298) (.v 15))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 16))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr292:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 50 (.v 6))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul (-6636298) (.v 16))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 17))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr293:FQ.R:=.le (.v 4) (.k 38)
private noncomputable def Bfr294:FQ.R:=.le (.add (.k 38) (.k 1)) (.v 4)
private noncomputable def Bfr295:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def Bfr296:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def Bfr297:FQ.R:=.le (.v 3) (.k 16)
private noncomputable def Bfr298:FQ.R:=.le (.add (.k 16) (.k 1)) (.v 3)
private noncomputable def Bfr299:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def Bfr300:FQ.R:=.le (.k 32) (.v 4)
private noncomputable def Bfr301:FQ.R:=.le (.v 2) (.v 0)
private noncomputable def Bfr302:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 0))
private noncomputable def Bfr303:FQ.R:=.le (.k 3) (.v 3)
private noncomputable def Bfr304:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 16))
private noncomputable def Bfr305:FQ.R:=.le (.mul 2 (.add (.k 16) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr306:FQ.R:=.le (.add (.mul 2 (.v 4)) (.v 3)) (.add (.v 2) (.v 1))
private noncomputable def Bfr307:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def Bfr308:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def Bfr309:FQ.R:=.le (.v 1) (.k 33)
private noncomputable def Bfr310:FQ.R:=.le (.add (.k 33) (.k 1)) (.v 0)
private noncomputable def Bfr311:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def Bfr312:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 50 (.v 6))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul (-6636298) (.v 16))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 18))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr313:FQ.R:=.le (.neg (.k 32)) (.v 18)
private noncomputable def Bfr314:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def Bfr315:FQ.R:=.le (.k 32) (.v 18)

private noncomputable def Bfr317:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 50 (.v 6))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul (-6636298) (.v 15))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 17))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr318:FQ.R:=.le (.k 32) (.v 17)
private noncomputable def Bfr319:FQ.R:=.le (.mul 3 (.k 32)) (.v 17)
private noncomputable def Bfr320:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def Bfr321:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr322:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 32))) (.v 18)
private noncomputable def Bfr323:FQ.R:=.le (.mul 3 (.k 32)) (.v 16)
private noncomputable def Bfr324:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 4))
private noncomputable def Bfr325:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def Bfr326:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def Bfr327:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def Bfr328:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def Bfr329:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def Bfr330:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 50 (.v 6))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul (-6636298) (.v 16))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 19))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr331:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 32))) (.v 19)
private noncomputable def Bfr332:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 32))) (.v 19)
private noncomputable def Bfr333:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17141283 (.sub (.v 0) (.v 1))) (.mul 17984189 (.v 1))) (.mul (-16893928) (.v 2))) (.mul 6359680 (.v 3))) (.mul 7598247 (.sub (.v 4) (.v 5)))) (.mul (-13957328) (.v 6))) (.mul (-1322748) (.sub (.v 7) (.v 5)))) (.mul 2002446 (.v 8))) (.mul 50 (.v 6))) (.mul 253935 (.v 9))) (.mul 1142783 (.v 10))) (.mul (-6636298) (.v 15))) (.mul 1195607 (.v 11))) (.mul 427245 (.v 12))) (.mul 315446 (.v 18))) (.mul 110229 (.v 13))) (.mul 199265 (.v 14))) (.k 0)
private noncomputable def Bfr334:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 32))) (.v 18)
private noncomputable def Bfr335:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 15)) (.k 32))
private noncomputable def Bfr336:FQ.R:=.le (.mul 4 (.v 15)) (.v 17)
private noncomputable def Bfr337:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 32))
private noncomputable def Bfr338:FQ.R:=.le (.v 4) (.k 31)
private noncomputable def Bfr339:FQ.R:=.le (.add (.k 31) (.k 1)) (.v 0)
private noncomputable def Bfr340:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 15))
private noncomputable def Bfr341:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 6)
private noncomputable def Bfr342:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 32))
private noncomputable def Bfr343:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def Bfr344:FQ.R:=.le (.k 3) (.v 6)
private noncomputable def Bfr345:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 2))
private noncomputable def Bfr346:FQ.R:=.le (.mul 4 (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def Bfr347:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def Bfr348:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def Bfr349:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def Bfr350:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def Bfr351:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.k 0)
@[reducible] private noncomputable def Bfrc0:List FQ.C:=[⟨[Bfr104,Bfr105],[1,1]⟩,⟨[Bfr134,Bfr135],[1,1]⟩,⟨[Bfr105,Bfr104],[1,1]⟩]
private theorem Bfrk0:FQ.allOk 1 Bfrc0=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc1:List FQ.C:=[⟨[Bfr105,Bfr284,Bfr285],[2,1,1]⟩,⟨[Bfr299,Bfr310,Bfr304],[1,1,1]⟩,⟨[Bfr299,Bfr104,Bfr328],[1,1,1]⟩,⟨[Bfr299,Bfr339,Bfr340],[1,1,1]⟩]
private theorem Bfrk1:FQ.allOk 2 Bfrc1=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc5:List FQ.C:=[⟨[Bfr299,Bfr300,Bfr301,Bfr302,Bfr303,Bfr304],[2,2,1,1,1,2]⟩,⟨[Bfr300,Bfr82,Bfr306,Bfr307,Bfr308,Bfr309],[12,1,6,(-6),2,10]⟩,⟨[Bfr25,Bfr3,Bfr324,Bfr57,Bfr105,Bfr325],[4,1,1,1,3,2]⟩]
private theorem Bfrk5:FQ.allOk 5 Bfrc5=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc6:List FQ.C:=[⟨[Bfr3,Bfr70,Bfr92,Bfr93,Bfr94],[4,4,4,1,4]⟩,⟨[Bfr233,Bfr234,Bfr235,Bfr236,Bfr237,Bfr238,Bfr239],[10,12,(-6),1,10,(-6),2]⟩,⟨[Bfr263,Bfr2,Bfr264,Bfr265,Bfr63,Bfr266],[2,1,1,1,(-3),1]⟩,⟨[Bfr263,Bfr2,Bfr264,Bfr63,Bfr266,Bfr265],[2,1,1,(-3),1,1]⟩,⟨[Bfr350,Bfr264,Bfr63,Bfr266,Bfr351],[1,1,(-5),1,1]⟩]
private theorem Bfrk6:FQ.allOk 6 Bfrc6=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc7:List FQ.C:=[⟨[Bfr25,Bfr201,Bfr3,Bfr221,Bfr226,Bfr341,Bfr342,Bfr343],[14,4,2,2,2,6,1,2]⟩]
private theorem Bfrk7:FQ.allOk 7 Bfrc7=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc8:List FQ.C:=[⟨[Bfr26,Bfr58,Bfr59,Bfr60,Bfr61,Bfr62,Bfr63,Bfr64,Bfr65],[10,135,(-20),1,1,5,(-135),65,80]⟩,⟨[Bfr3,Bfr70,Bfr59,Bfr60,Bfr71,Bfr57,Bfr72,Bfr73],[93,93,(-10),1,15,98,3,60]⟩,⟨[Bfr25,Bfr201,Bfr24,Bfr3,Bfr202,Bfr203,Bfr204,Bfr205,Bfr206],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr25,Bfr201,Bfr24,Bfr3,Bfr202,Bfr203,Bfr204,Bfr205,Bfr207],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[Bfr25,Bfr201,Bfr24,Bfr3,Bfr202,Bfr203,Bfr205,Bfr337,Bfr338],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr25,Bfr201,Bfr3,Bfr202,Bfr203,Bfr204,Bfr205,Bfr337,Bfr344],[14,6,2,2,2,5,(-1),1,1]⟩]
private theorem Bfrk8:FQ.allOk 8 Bfrc8=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc9:List FQ.C:=[⟨[Bfr88,Bfr25,Bfr201,Bfr112,Bfr3,Bfr221,Bfr222,Bfr223,Bfr224,Bfr225],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[Bfr25,Bfr112,Bfr3,Bfr221,Bfr222,Bfr226,Bfr223,Bfr224,Bfr227,Bfr228],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[Bfr58,Bfr253,Bfr254,Bfr255,Bfr256,Bfr257,Bfr258,Bfr259,Bfr63,Bfr64],[2,40,40,80,(-10),1,40,2,(-42),30]⟩]
private theorem Bfrk9:FQ.allOk 9 Bfrc9=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc10:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr15],[1,3672310,5672257,142879,300,1864541,251455,2111051,1827973,5457461,1827673,6535841,(-5583383),569401,70719,310753]⟩,⟨[Bfr0,Bfr1,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr14,Bfr16,Bfr17],[1,3672310,5672257,142879,300,251455,2111051,1827973,5457461,1827673,6535841,(-5583383),569401,70719,1864541,310753]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr39,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr74,Bfr76],[4,14689240,2277604,59137856,570316,7458164,29139336,14569668,14618984,26146964,(-5583983),282876,1243012,6125464,14621384,1005820]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr3,Bfr5,Bfr88,Bfr34,Bfr81,Bfr35,Bfr10,Bfr11,Bfr84,Bfr89,Bfr90,Bfr17],[12,44067720,6832812,48269980,1710948,22374492,42964368,1192932,1005820,82694684,27068808,56088208,82701884,26810149,848628,3729036]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr95,Bfr96,Bfr30,Bfr97,Bfr54,Bfr73,Bfr98],[12,44067720,6832812,52286728,133556616,27857912,26146964,22374492,3017460,848628,(-6224351),3729036,113564972,96150880,87418008,25332612]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr99,Bfr3,Bfr5,Bfr6,Bfr7,Bfr100,Bfr95,Bfr30,Bfr97,Bfr54,Bfr73,Bfr101],[2,7344620,1138802,22259436,13073482,285158,3729082,502910,4222102,52065,141438,621506,27641950,33456456,14569668,13072282]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr99,Bfr3,Bfr5,Bfr6,Bfr7,Bfr95,Bfr96,Bfr30,Bfr97,Bfr54,Bfr73,Bfr80],[4,14689240,2277604,70663436,2400,570316,7458164,1005820,8444204,282876,(-6432011),1243012,55283900,66912912,29139336,26144564]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr35,Bfr100,Bfr95,Bfr30,Bfr73,Bfr75],[2,7344620,1138802,21510143,27961651,14106733,13821575,3729082,502910,4222102,6131807,3694482,141438,621506,14569668,28391243]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr100,Bfr95,Bfr30,Bfr109,Bfr110,Bfr73,Bfr111,Bfr112],[2,7344620,1138802,35332918,285158,3729082,502910,4222102,3694482,141438,621506,33456456,13821575,14569668,27641950,28391243]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr113,Bfr100,Bfr95,Bfr30,Bfr109,Bfr73,Bfr111,Bfr114],[1,3672310,569401,11129718,142579,1864541,251455,2111051,6536741,1847241,70719,310753,(-3630088),7284834,13820975,7284834]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr6,Bfr34,Bfr106,Bfr35,Bfr113,Bfr115,Bfr100,Bfr95,Bfr16,Bfr17],[1,3672310,569401,4040765,13625094,142579,251455,2111051,3062732,9780210,3474009,7284834,1847241,70719,1864541,310753]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr34,Bfr106,Bfr35,Bfr113,Bfr115,Bfr95,Bfr116,Bfr117],[1,3672310,569401,4040765,13625094,142579,1864541,251455,2111051,3062732,9780210,3474009,7284834,70719,1847241,310753]⟩]
private theorem Bfrk10:FQ.allOk 15 Bfrc10=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc11:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr26,Bfr3,Bfr5,Bfr6,Bfr27,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr32],[1548,5684735880,881432748,5588315421,27015976840,3908474301,220712292,2886309468,207701954,1055095658,3148066099,22780022964,(-4271192737),109473012,481045644,147343728,181550386]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr5,Bfr33,Bfr6,Bfr34,Bfr35,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr37],[1,3672310,569401,131673238,125123568,142579,1864541,46603328,251455,3642417,141851796,(-21242266),70719,310753,3642417,1531366,50245745]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr26,Bfr3,Bfr5,Bfr33,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr38],[28,102824680,15943228,42869094,282941520,60390768,3992212,52207148,33818808,101987676,410869652,(-77061365),1980132,8701084,1384892,42878248,3520370]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr33,Bfr7,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr40],[212,778529720,120713012,30226748,395282692,773718098,227587746,940329866,219955066,114689428,552237338,1163610116,(-614311003),14992428,65879636,25908802,26654230]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr26,Bfr3,Bfr5,Bfr7,Bfr34,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr41,Bfr42],[28,102824680,15943228,267610732,13173274,3992212,52207148,21248650,37860778,64126898,303873660,(-77061365),1980132,8701084,1384892,53497996,3520370]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr33,Bfr7,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr43],[212,778529720,120713012,30226748,395282692,2081284098,330684296,253857716,116858516,1437342728,655333888,399186916,(-664602003),14992428,65879636,51054302,26654230]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr33,Bfr7,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr44],[212,778529720,120713012,30226748,395282692,1829829098,162209446,452507166,285333366,1070218428,486859038,751223916,(-634427403),14992428,65879636,35967002,26654230]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr26,Bfr3,Bfr5,Bfr6,Bfr45,Bfr27,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr32],[1548,5684735880,881432748,5588315421,27015976840,3908474301,220712292,2886309468,60358226,147343728,1055095658,3148066099,22780022964,(-4271192737),109473012,481045644,181550386]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr25,Bfr26,Bfr3,Bfr5,Bfr27,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr32],[108,396609480,61495308,773952994,2390406474,117248316,15398532,201370428,135785700,297001350,126370956,1755763068,(-325733381),7637652,33561324,4830278,12666306]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr33,Bfr7,Bfr8,Bfr35,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr37],[3,11016930,1708203,4331818,20251344,427737,5593623,30925698,6333153,6767202,21562980,14310852,(-15376918),212157,932259,251455,34697523]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr24,Bfr2,Bfr25,Bfr26,Bfr3,Bfr5,Bfr33,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr38],[4,14689240,2277604,3552214,8309352,35672016,9022936,570316,7458164,5029100,14569668,56321564,(-10613083),282876,1243012,6125464,502910]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr33,Bfr7,Bfr8,Bfr9,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr40],[4,14689240,2277604,10366533,570316,7458164,15087300,8444204,13597067,15542269,7541250,13597067,16088764,(-10613083),282876,1243012,502910]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr48,Bfr3,Bfr5,Bfr39,Bfr34,Bfr9,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr41,Bfr42],[4,14689240,2277604,15565216,4800,570316,7458164,3225734,10417392,8304552,41239064,(-10613083),282876,1243012,1973188,7541250,502910]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr3,Bfr5,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr56,Bfr57],[13076,48019125560,7445487476,97913413568,1864363004,24380738116,47628244692,30799811784,142925955556,(-32248643947),924721644,4063406228,1178492928,20024141816,220967424,689388052,55482353064]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr33,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr67,Bfr68,Bfr69],[10500,38559255000,5978710500,1497079500,19577680500,37630517490,38245378500,87823197000,(-22345281745),742549500,3262906500,544261456,16079343000,224471181,558550770,27836744850,53453377315]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr3,Bfr5,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr74,Bfr75],[108,396609480,61495308,1937356044,15398532,201370428,393381036,517147668,1613428500,(-246320441),7637652,33561324,8046560,165387528,1508730,685687318,515190672]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr33,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr44,Bfr66],[4,14689240,2277604,2825283,570316,7458164,21374875,8444204,45025342,19312894,27425892,6030564,(-10613083),282876,1243012,502910,13828825]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr3,Bfr5,Bfr33,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr44,Bfr68,Bfr77],[16,58756960,9110416,58563148,2281264,29832656,178977072,58278672,95940004,115137396,(-65206117),1131504,4972048,24501856,2011640,38162272,91015140]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr7,Bfr8,Bfr35,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr68,Bfr78,Bfr79,Bfr80],[103,378247930,58648303,14685637,192047723,217438253,134358026,838311556,442347964,(-184270807),7284057,32007559,28580181,428702715,981274261,59840678,1406820922]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr44,Bfr78,Bfr75],[48,176270880,27331248,240555653,87434820,6843792,89497968,174836016,401477472,(-29178314),3394512,14916144,3520370,73505568,754365,322307328,228973632]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr33,Bfr7,Bfr34,Bfr35,Bfr10,Bfr11,Bfr29,Bfr30,Bfr68,Bfr78,Bfr76],[2,7344620,1138802,49924507,285158,3729082,5330339,846258,3375844,21827444,3908990,1905516,141438,621506,5330339,11167966,502910]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr26,Bfr3,Bfr7,Bfr45,Bfr8,Bfr27,Bfr81,Bfr10,Bfr11,Bfr28,Bfr29,Bfr16,Bfr17],[172,631637320,97936972,1835812842,372229278,24523588,347877428,41347342,218067790,41347342,634306,677314442,1658545916,(-329149013),12163668,320701052,53449516]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr25,Bfr3,Bfr5,Bfr45,Bfr34,Bfr81,Bfr35,Bfr10,Bfr11,Bfr83,Bfr84,Bfr85,Bfr86,Bfr17],[28,102824680,15943228,160368140,3992212,52207148,1790182,17104964,1750186,141635712,95383828,148177578,1790182,157764150,(-60170105),1980132,8701084]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr100,Bfr95,Bfr30,Bfr54,Bfr73,Bfr103,Bfr41],[12,44067720,6832812,165851700,133556616,27857912,26146964,22374492,3017460,25332612,50558135,848628,3729036,96150880,87418008,227129944,113564972]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr100,Bfr95,Bfr30,Bfr54,Bfr73,Bfr103,Bfr41,Bfr43],[4,14689240,2277604,52769350,13338452,12638704,12068388,7458164,8444204,20205445,282876,1243012,18639360,29139336,102531848,31149524,502910]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr100,Bfr95,Bfr30,Bfr54,Bfr73,Bfr103,Bfr41,Bfr44],[6,22033860,3416406,79154025,12464028,21472606,20617132,11187246,12666306,30936805,424314,1864518,17900840,43709004,151283222,49238836,754365]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr106,Bfr100,Bfr95,Bfr30,Bfr97,Bfr54,Bfr107,Bfr108,Bfr32],[18,66101580,10249218,149316303,73671864,2566422,33561738,2415139,244324398,11023840,1272942,5593554,88905992,301108104,134307896,10555255,2111051]⟩,⟨[Bfr118,Bfr23,Bfr2,Bfr99,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr106,Bfr120,Bfr121,Bfr122,Bfr123,Bfr124,Bfr117],[1,569401,17561878,5652203,246709,104130,1864541,251455,2111051,2490584,572148,3672310,10874908,13821124,70719,7388964,310753]⟩,⟨[Bfr118,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr120,Bfr121,Bfr122,Bfr123,Bfr124,Bfr125,Bfr17],[12,6832812,106455392,79389740,27857912,26146964,22374492,3017460,25332612,36752784,44067720,180293704,59398096,848628,113564972,6224351,3729036]⟩,⟨[Bfr118,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr120,Bfr121,Bfr122,Bfr28,Bfr90,Bfr17,Bfr124],[12,6832812,106455392,79389740,27857912,26146964,22374492,3017460,25332612,36752784,44067720,180293704,59398096,(-3678467),848628,3729036,113564972]⟩,⟨[Bfr118,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr122,Bfr28,Bfr90,Bfr136,Bfr124,Bfr137,Bfr17],[12,6832812,106455392,79389740,27857912,26146964,22374492,3017460,25332612,36752784,59398096,(-3678467),848628,180293704,113564972,(-44067720),3729036]⟩,⟨[Bfr118,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr122,Bfr28,Bfr90,Bfr124,Bfr138,Bfr139,Bfr17],[12,6832812,106455392,79389740,27857912,26146964,22374492,3017460,25332612,36752784,59398096,(-3678467),848628,113564972,(-165604464),14689240,3729036]⟩]
private theorem Bfrk11:FQ.allOk 16 Bfrc11=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc12:List FQ.C:=[⟨[Bfr118,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr122,Bfr28,Bfr90,Bfr124,Bfr140,Bfr141,Bfr17],[12,6832812,106455392,79389740,27857912,26146964,22374492,3017460,25332612,36752784,59398096,(-3678467),848628,113564972,136225984,44067720,3729036]⟩,⟨[Bfr118,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr120,Bfr121,Bfr122,Bfr148,Bfr149,Bfr13,Bfr17,Bfr124],[12,106455392,79389740,27857912,26146964,22374492,3017460,25332612,36752784,44067720,180293704,59398096,6224351,848628,6832812,3729036,113564972]⟩,⟨[Bfr118,Bfr1,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr34,Bfr122,Bfr181,Bfr182,Bfr163,Bfr173,Bfr165,Bfr183,Bfr184],[1,3672310,39076340,6519644,6377065,1864541,251455,3062732,2111051,13821124,4118796,7575330,569401,70719,310753,17780695,7170147]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr34,Bfr119,Bfr122,Bfr158,Bfr182,Bfr163,Bfr173,Bfr165,Bfr183,Bfr185],[1,3672310,155628,31331955,142579,1864541,251455,2111051,3062732,13665496,8237592,7575330,569401,70719,310753,7284834,13821575]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr186,Bfr122,Bfr158,Bfr182,Bfr166,Bfr173,Bfr167],[3,11016930,17425652,29035631,6964478,6536741,5593623,754365,6333153,34927984,28391243,24037720,(-3678467),22725990,1708203,212157,932259]⟩,⟨[Bfr118,Bfr1,Bfr23,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr182,Bfr229,Bfr230,Bfr162,Bfr231,Bfr73,Bfr232,Bfr54],[12,44067720,6832812,133556616,27857912,26146964,22374492,3017460,25332612,90903960,(-3678467),848628,3729036,279418460,87418008,165853488,96150880]⟩,⟨[Bfr118,Bfr1,Bfr23,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr122,Bfr182,Bfr229,Bfr230,Bfr162,Bfr73,Bfr240,Bfr241],[4,14689240,2277604,43657884,137578748,570316,7458164,1005820,8444204,66912912,30301320,(-5583983),282876,1243012,29139336,55286300,26146964]⟩,⟨[Bfr118,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr122,Bfr182,Bfr229,Bfr230,Bfr162,Bfr73,Bfr242],[2,7344620,1138802,21510441,27961651,14106733,13821575,3729082,502910,4222102,6131807,15150660,4118796,141438,621506,14569668,28391243]⟩,⟨[Bfr274,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr48,Bfr14,Bfr15],[2,4004892,7895784,1686411,599,2391214,507870,2285566,1530270,11021926,1529671,15363059,(-12718162),854490,630892,220458,398530]⟩,⟨[Bfr274,Bfr1,Bfr2,Bfr3,Bfr4,Bfr6,Bfr7,Bfr8,Bfr9,Bfr10,Bfr11,Bfr12,Bfr13,Bfr48,Bfr14,Bfr16,Bfr17],[2,4004892,7895784,1686411,599,507870,2285566,1530270,11021926,1529671,15363059,(-12718162),854490,630892,220458,2391214,398530]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr279,Bfr2,Bfr3,Bfr5,Bfr39,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr74,Bfr76],[2,4004892,854490,630892,21975854,1685812,2391214,12550998,6275499,3058144,15364856,(-3179840),220458,398530,3989933,3059342,507870]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr279,Bfr47,Bfr2,Bfr3,Bfr5,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr282,Bfr283],[2,4004892,854490,630892,9491656,21975854,1685812,2391214,6275499,3058144,15364856,(-3179840),220458,398530,3989933,507870,12550998]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr95,Bfr96,Bfr286,Bfr30,Bfr97,Bfr54,Bfr73,Bfr287],[3,6007338,1281735,15363059,28376565,10211146,7682428,3586821,761805,330687,(-1920607),946338,597795,26508925,19952072,11969799,3428349]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr2,Bfr99,Bfr3,Bfr5,Bfr6,Bfr7,Bfr95,Bfr286,Bfr30,Bfr97,Bfr54,Bfr73,Bfr101],[1,2002446,427245,9458855,7682428,842906,1195607,253935,1142783,110229,315446,199265,13957328,16893928,6275499,7681829]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr115,Bfr95,Bfr96,Bfr286,Bfr30,Bfr97,Bfr54,Bfr73,Bfr80],[4,8009784,1708980,68562736,3371624,4782428,1015740,4571132,2396,440916,(-7681829),1261784,797060,55829312,67575712,25101996,30729712]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr47,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr35,Bfr100,Bfr95,Bfr286,Bfr30,Bfr73,Bfr75],[4,8009784,1708980,40646882,59270134,31287478,27915854,4782428,1015740,4571132,15182430,6275499,440916,1261784,797060,25101996,53017850]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr106,Bfr95,Bfr286,Bfr30,Bfr97,Bfr54,Bfr107,Bfr287],[1,2002446,427245,7681829,9458855,842906,1195607,253935,7682428,110229,315446,199265,6275499,16893928,3692495,1142783]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr100,Bfr95,Bfr286,Bfr30,Bfr109,Bfr110,Bfr73,Bfr111,Bfr112],[4,8009784,1708980,68565132,3371624,4782428,1015740,4571132,6275499,440916,1261784,797060,67575712,27915854,25101996,55829312,53017850]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr113,Bfr100,Bfr95,Bfr286,Bfr30,Bfr109,Bfr73,Bfr111,Bfr114],[4,8009784,1708980,37835420,3371624,4782428,1015740,4571132,30729712,6275499,440916,1261784,797060,(-18985708),25101996,55829312,25101996]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr279,Bfr47,Bfr2,Bfr3,Bfr4,Bfr6,Bfr34,Bfr106,Bfr35,Bfr115,Bfr100,Bfr95,Bfr16,Bfr17],[12,24029352,5126940,3785352,23840720,167077508,24884852,14769980,3047220,13713396,47879196,143647216,90075968,18826497,1322748,14347284,2391180]⟩,⟨[Bfr274,Bfr1,Bfr23,Bfr279,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr34,Bfr106,Bfr35,Bfr113,Bfr115,Bfr95,Bfr116,Bfr117],[4,8009784,1708980,1261784,17793560,50769176,3371624,4782428,1015740,4571132,15959732,38035752,14769980,25101996,440916,6275499,797060]⟩]
private theorem Bfrk12:FQ.allOk 16 Bfrc12=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc13:List FQ.C:=[⟨[Bfr0,Bfr1,Bfr23,Bfr2,Bfr26,Bfr3,Bfr5,Bfr7,Bfr8,Bfr9,Bfr49,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr43,Bfr50],[300,1101693000,170820300,2201855065,2959538545,42773700,559362300,633315300,4286519795,1453501595,2745594570,2509234200,(-785912135),21215700,93225900,2013818,34697523,2745594570]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr51,Bfr39,Bfr34,Bfr52,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr53,Bfr54,Bfr55],[300,1101693000,170820300,42773700,559362300,454881045,3962735795,1092725100,2745594570,(-785912135),21215700,93225900,2013818,459409800,34697523,454881045,5018468400,3441412685]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr3,Bfr5,Bfr7,Bfr51,Bfr8,Bfr9,Bfr35,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr43,Bfr53,Bfr66],[600,2203386000,341640600,85547400,1118724600,1266630600,4474905505,4026938710,1391636230,3030733920,3503101440,(-1571824270),42431400,186451800,4027636,69395046,4474905505,5491189140]⟩,⟨[Bfr0,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr49,Bfr95,Bfr96,Bfr30,Bfr54,Bfr73,Bfr37,Bfr50,Bfr102],[1,3672310,569401,13820975,17666459,142579,1864541,251455,2111051,6536741,70719,(-3242338),310753,16728228,7284834,6536741,6536741,20358316]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr27,Bfr128,Bfr129,Bfr130,Bfr123,Bfr131,Bfr117],[20,11388020,276422480,109029388,104733468,84284844,81433264,37290820,5029100,42221020,194998236,113564972,73446200,149069544,8553577,1414380,113564972,6215060]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr27,Bfr128,Bfr129,Bfr130,Bfr123,Bfr131,Bfr17],[20,11388020,276422480,109029388,104733468,84284844,81433264,37290820,5029100,42221020,194998236,113564972,73446200,149069544,8553577,1414380,113564972,6215060]⟩,⟨[Bfr127,Bfr23,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr128,Bfr129,Bfr122,Bfr28,Bfr90,Bfr17,Bfr131,Bfr132],[48,27331248,575586494,570458902,317919186,311075394,89497968,12069840,101330448,49003712,176270880,1051580268,85236150,88529901,3394512,14916144,619462614,578177802]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr128,Bfr122,Bfr28,Bfr90,Bfr17,Bfr131,Bfr133],[12,6832812,187712468,162814288,11167192,35663952,33953004,22374492,3017460,25332612,12250928,44067720,52675792,224553,848628,3729036,23418120,74534772]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr28,Bfr90,Bfr142,Bfr131,Bfr143,Bfr17],[60,34164060,829267440,327088164,34760128,279440276,252854532,244299792,111872460,15087300,126663060,61254640,38390151,4243140,447208632,340694916,(-220338600),18645180]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr28,Bfr90,Bfr131,Bfr144,Bfr145,Bfr17],[60,34164060,829267440,327088164,34760128,279440276,252854532,244299792,111872460,15087300,126663060,61254640,38390151,4243140,340694916,(-373762432),73446200,18645180]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr28,Bfr90,Bfr131,Bfr146,Bfr141,Bfr17],[60,34164060,829267440,327088164,34760128,279440276,252854532,244299792,111872460,15087300,126663060,61254640,38390151,4243140,340694916,226870032,220338600,18645180]⟩,⟨[Bfr127,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr34,Bfr27,Bfr128,Bfr129,Bfr122,Bfr150,Bfr151,Bfr148,Bfr149,Bfr13,Bfr17,Bfr131],[24,181460910,438203352,48767806,44748984,6034920,50665224,24501856,88135440,126509446,195591976,45345910,171178214,15922711,1697256,13665624,7458072,24501856]⟩,⟨[Bfr127,Bfr23,Bfr2,Bfr3,Bfr5,Bfr45,Bfr34,Bfr119,Bfr27,Bfr128,Bfr129,Bfr122,Bfr151,Bfr152,Bfr153,Bfr149,Bfr89,Bfr17],[4,2277604,96159040,570316,7458164,1005820,8444204,9233468,1005820,14689240,9120668,56673624,24732748,383308,38216804,282876,8444251,1243012]⟩,⟨[Bfr127,Bfr23,Bfr2,Bfr3,Bfr5,Bfr45,Bfr34,Bfr119,Bfr27,Bfr128,Bfr129,Bfr122,Bfr151,Bfr152,Bfr153,Bfr155,Bfr29,Bfr17],[4,2277604,96159040,570316,7458164,1005820,8444204,9233468,1005820,14689240,9120668,56673624,24732748,383308,38216804,7595623,282876,1243012]⟩,⟨[Bfr127,Bfr23,Bfr2,Bfr3,Bfr5,Bfr45,Bfr34,Bfr119,Bfr27,Bfr128,Bfr129,Bfr122,Bfr151,Bfr152,Bfr153,Bfr157,Bfr90,Bfr17],[4,2277604,96159040,570316,7458164,1005820,8444204,9233468,1005820,14689240,9120668,56673624,24732748,383308,38216804,7595623,282876,1243012]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr121,Bfr122,Bfr158,Bfr13,Bfr168,Bfr159,Bfr169,Bfr162],[6,22033860,53227696,39694870,13928956,13073482,11187246,1508730,12666306,18376392,68112992,29699048,(-7356934),3416406,28391243,424314,28391243,1864518]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr121,Bfr122,Bfr158,Bfr13,Bfr159,Bfr169,Bfr168,Bfr162],[6,22033860,53227696,39694870,13928956,13073482,11187246,1508730,12666306,18376392,68112992,29699048,(-7356934),3416406,424314,28391243,28391243,1864518]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr34,Bfr121,Bfr122,Bfr158,Bfr13,Bfr159,Bfr169,Bfr168,Bfr162],[6,22033860,34851304,58071262,13928956,13073482,11187246,1508730,18376392,12666306,68112992,48075440,(-7356934),3416406,424314,28391243,28391243,1864518]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr121,Bfr122,Bfr158,Bfr172,Bfr163,Bfr170,Bfr169,Bfr164],[6,22033860,53227696,39694870,13928956,13073482,11187246,1508730,12666306,18376392,68112992,29699048,(-7356934),28391243,3416406,424314,28391243,1864518]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr121,Bfr122,Bfr158,Bfr163,Bfr170,Bfr169,Bfr172,Bfr164],[6,22033860,53227696,39694870,13928956,13073482,11187246,1508730,12666306,18376392,68112992,29699048,(-7356934),3416406,424314,28391243,28391243,1864518]⟩,⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr34,Bfr121,Bfr122,Bfr158,Bfr163,Bfr170,Bfr169,Bfr172,Bfr164],[6,22033860,34851304,58071262,13928956,13073482,11187246,1508730,18376392,12666306,68112992,48075440,(-7356934),3416406,424314,28391243,28391243,1864518]⟩]
private theorem Bfrk13:FQ.allOk 17 Bfrc13=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc14:List FQ.C:=[⟨[Bfr118,Bfr1,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr34,Bfr121,Bfr158,Bfr163,Bfr173,Bfr169,Bfr178,Bfr165,Bfr179,Bfr36,Bfr54],[2,7344620,27642248,7689768,285158,3729082,502910,7284834,40135640,(-11167966),1138802,141438,13821575,13821575,621506,13073482,3062732,33456456]⟩,⟨[Bfr118,Bfr1,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr121,Bfr122,Bfr158,Bfr178,Bfr163,Bfr173,Bfr169,Bfr165,Bfr109,Bfr73],[6,22033860,92922566,13928956,13073482,11187246,1508730,12666306,68112992,82926744,(-7356934),28391243,3416406,424314,28391243,1864518,(-34851304),43709004]⟩,⟨[Bfr127,Bfr1,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr122,Bfr210,Bfr211,Bfr85,Bfr13,Bfr212,Bfr17],[4,14689240,166018472,25848278,42553760,41983444,7458164,1005820,8444204,9713112,40821460,55284496,64241978,(-35561390),15407739,2277604,282876,1243012]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr211,Bfr217,Bfr218,Bfr164],[20,73446200,11388020,276422480,109029388,39734056,64999412,84284844,81433264,37290820,5029100,42221020,48565560,75623344,(-113564972),12796717,1414380,6215060]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr211,Bfr219,Bfr13,Bfr220,Bfr165],[20,73446200,276422480,109029388,39734056,64999412,84284844,81433264,37290820,5029100,42221020,48565560,75623344,(-113564972),12796717,11388020,1414380,6215060]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr129,Bfr122,Bfr211,Bfr229,Bfr230,Bfr162,Bfr98,Bfr108,Bfr243],[8,29378480,4555208,312610720,85107520,83966888,14916328,2011640,58278672,81642920,110568992,(-71122780),(-1305511),565752,2486024,16888408,71122780,128483956]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr119,Bfr211,Bfr187,Bfr229,Bfr230,Bfr162,Bfr107,Bfr98,Bfr108,Bfr244],[4,14689240,2277604,55284496,70665836,570316,7458164,1005820,66912912,(-14569668),1161984,4595175,282876,1243012,37773576,8444204,14569668,40716632]⟩,⟨[Bfr127,Bfr1,Bfr47,Bfr25,Bfr3,Bfr5,Bfr6,Bfr8,Bfr27,Bfr245,Bfr246,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr32,Bfr248],[36,132203160,37738718,1520833214,5132844,67123476,4830278,285329710,168454238,49114576,488648796,76253576,(-92476867),20498436,2545884,11187108,4222102,605524268]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr3,Bfr5,Bfr45,Bfr27,Bfr122,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr32,Bfr249],[324,1189828440,2306865452,3789990906,46195596,604111284,43472502,660099012,4759846860,1782047036,4919509188,5165237152,(-919236807),184485924,22912956,100683972,37998918,573154008]⟩,⟨[Bfr127,Bfr1,Bfr25,Bfr48,Bfr3,Bfr5,Bfr34,Bfr122,Bfr211,Bfr246,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr250,Bfr248],[4,14689240,141515692,10360180,570316,7458164,14569668,2050828,(-5331080),51594444,19639160,(-10613083),2277604,282876,1243012,6125464,502910,53233668]⟩,⟨[Bfr127,Bfr1,Bfr3,Bfr5,Bfr34,Bfr122,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr251,Bfr250,Bfr249,Bfr252,Bfr54],[124,455366440,17679796,231203084,451659708,1066242112,2343898792,5627138504,(-948551813),70605724,8769156,38533372,189889384,1568450452,77544834,920873188,123909248,1008058160]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr3,Bfr5,Bfr34,Bfr122,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr251,Bfr249,Bfr260],[4,14689240,17510920,137578748,570316,7458164,14569668,66912912,13073482,56448284,(-5583983),2277604,282876,1243012,6125464,13073482,42212818,1005820]⟩,⟨[Bfr127,Bfr1,Bfr2,Bfr48,Bfr3,Bfr5,Bfr34,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr261,Bfr262,Bfr54],[12,44067720,125637932,13534404,1710948,22374492,43709004,65862132,168964692,165384816,(-31839249),6832812,848628,3729036,18376392,57122140,1508730,288035476]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr25,Bfr3,Bfr5,Bfr34,Bfr122,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr267,Bfr268],[12,44067720,253167472,9518424,1710948,22374492,43709004,210257160,119629336,316731900,245850416,(-46926549),6832812,848628,3729036,18376392,57243408,3017460]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr5,Bfr45,Bfr34,Bfr27,Bfr122,Bfr245,Bfr211,Bfr246,Bfr187,Bfr157,Bfr86,Bfr17],[12,44067720,6832812,185777532,44464752,1710948,22374492,3017460,25332612,12250928,5427632,22334216,57769180,56881232,117105456,22786869,848628,3729036]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr24,Bfr2,Bfr3,Bfr5,Bfr45,Bfr27,Bfr122,Bfr245,Bfr211,Bfr246,Bfr187,Bfr90,Bfr270,Bfr32,Bfr17],[108,396609480,61495308,1278425380,499124958,15398532,201370428,14490834,220033004,822410276,530331900,1448785060,191051336,1594378160,7637652,306412269,12666306,33561324]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr24,Bfr2,Bfr25,Bfr3,Bfr5,Bfr34,Bfr211,Bfr246,Bfr187,Bfr90,Bfr270,Bfr36,Bfr251,Bfr250,Bfr17],[4,14689240,2277604,47900120,23078104,38949136,570316,7458164,14569668,12413476,26465512,55128272,282876,10613083,6125464,7384376,502910,1243012]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr2,Bfr3,Bfr5,Bfr34,Bfr122,Bfr245,Bfr246,Bfr271,Bfr187,Bfr90,Bfr270,Bfr36,Bfr261,Bfr262,Bfr17],[12,44067720,6832812,150312280,1710948,22374492,43709004,60488640,5029100,50718122,23649314,165384816,848628,31839249,18376392,32447792,1508730,3729036]⟩,⟨[Bfr127,Bfr1,Bfr23,Bfr24,Bfr25,Bfr3,Bfr5,Bfr34,Bfr122,Bfr245,Bfr211,Bfr187,Bfr90,Bfr270,Bfr36,Bfr267,Bfr268,Bfr17],[12,44067720,6832812,253167472,9518424,1710948,22374492,43709004,210257160,119629336,316731900,245850416,848628,46926549,18376392,57243408,3017460,3729036]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr245,Bfr272,Bfr211,Bfr246,Bfr273,Bfr143,Bfr220,Bfr30],[12,6832812,200575870,51169998,61838487,6880257,22374492,3017460,25332612,29139336,8098741,26623641,(-31466754),9395952,(-48492232),(-44067720),848628,3729036]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr245,Bfr272,Bfr211,Bfr246,Bfr144,Bfr145,Bfr220,Bfr30],[12,6832812,200575870,51169998,61838487,6880257,22374492,3017460,25332612,29139336,8098741,26623641,(-31466754),9395952,(-33802992),14689240,848628,3729036]⟩,⟨[Bfr127,Bfr23,Bfr24,Bfr2,Bfr25,Bfr3,Bfr5,Bfr6,Bfr7,Bfr34,Bfr27,Bfr272,Bfr211,Bfr246,Bfr146,Bfr141,Bfr220,Bfr30],[12,6832812,199357386,52388482,49810930,68718744,22374492,3017460,2864115,22468497,14160338,33503898,(-47664236),25593434,4424512,44067720,848628,3729036]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr24,Bfr25,Bfr26,Bfr3,Bfr5,Bfr6,Bfr27,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr32],[1548,3099786408,661375260,488310408,2642281701,21649868836,3611679141,1304818488,1850799636,294812042,694781510,3323667271,20229776664,(-3850759180),170634492,308462220,203384820,98279338]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr24,Bfr25,Bfr3,Bfr5,Bfr33,Bfr6,Bfr34,Bfr35,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr37],[2,4004892,854490,630892,223014091,210865392,1685812,2391214,84395345,507870,6275499,244653248,(-38398549),220458,398530,6275499,3989933,90670844]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr24,Bfr25,Bfr26,Bfr3,Bfr5,Bfr33,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr38],[42,84102732,17944290,13248732,87199010,476655156,49631168,35402052,50215494,53009155,131785479,646426416,(-120737380),4629618,8369130,317195,83788593,5332635]⟩]
private theorem Bfrk14:FQ.allOk 17 Bfrc14=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc15:List FQ.C:=[⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr40],[106,212259276,45287970,33437276,89348036,126734342,394235733,458742520,145182907,97084744,187418540,659417272,(-322158904),11684274,21122090,9520917,24047909,13458555]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr26,Bfr3,Bfr5,Bfr34,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr41,Bfr42],[84,168205464,35888580,26497464,817819672,6077021,70804104,100430988,117376488,146194470,972260342,(-241474760),9259236,16738260,634390,21382716,160296245,10665270]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr7,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr43],[106,212259276,45287970,33437276,89348036,126734342,1054466733,28008766,112121245,93126232,764933794,239475215,273436072,(-347552404),11684274,21122090,22217667,13458555]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr31,Bfr36,Bfr44],[106,212259276,45287970,33437276,89348036,126734342,927499233,212425570,178194457,579561244,154406990,451190572,(-332316304),11684274,21122090,14599617,57059459,13458555]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr6,Bfr45,Bfr8,Bfr27,Bfr10,Bfr11,Bfr84,Bfr28,Bfr29,Bfr30,Bfr32],[774,1549893204,330687630,244155204,8182652717,652409244,925399818,45713611,101692410,3611679141,347390755,3467673206,6987907911,3126980421,(-1925379590),85317246,154231110,49139669]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr8,Bfr27,Bfr35,Bfr10,Bfr11,Bfr84,Bfr28,Bfr29,Bfr30,Bfr46,Bfr32],[54,108132084,23071230,17034084,375703841,45516924,64562778,30348186,68562450,219413961,64627146,435372625,390862247,(-154419640),5952366,10760310,3428047,3428349]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr47,Bfr2,Bfr3,Bfr5,Bfr33,Bfr7,Bfr8,Bfr35,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr37],[1,2002446,427245,315446,376324,7199475,842906,1195607,11491453,1142783,1196799,9421630,3736149,(-5626652),110229,199265,84645,12761128]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr24,Bfr2,Bfr25,Bfr26,Bfr3,Bfr5,Bfr33,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr38],[2,4004892,854490,630892,3955975,634390,22335356,2393598,1685812,2391214,2539350,6275499,30600956,(-5719190),220458,398530,3989933,253935]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr2,Bfr3,Bfr5,Bfr33,Bfr7,Bfr8,Bfr9,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr40],[4,8009784,1708980,1261784,3347555,3371624,4782428,15236100,4571132,9407717,15694279,7615654,9407717,20572312,(-11438380),440916,797060,507870]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr48,Bfr3,Bfr5,Bfr39,Bfr34,Bfr9,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr41,Bfr42],[2,4004892,854490,630892,12182748,2396,1685812,2391214,3027685,5959502,631994,22985302,(-5719190),220458,398530,3673936,3807827,253935]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr39,Bfr34,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr56,Bfr54,Bfr55],[3000,6007338000,1281735000,946338000,2528718000,3586821000,32212049415,39723325090,9413248500,(-9067077820),330687000,597795000,22805191,5984899500,406926591,120463755,50681784000,29719515640]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr34,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr56,Bfr54,Bfr57,Bfr69],[3000,6007338000,1281735000,946338000,2528718000,3586821000,32212049415,9413248500,(-9067077820),330687000,597795000,22805191,5984899500,406926591,120463755,50681784000,10003809450,39723325090]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr56,Bfr74],[180,360440280,76904100,56780280,6293280822,151723080,215209260,564794910,3305254302,3014466780,(-683633870),19841220,35867700,33469328,359093970,6275499,67250682,4006126177]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr34,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr67,Bfr68,Bfr69],[5250,10512841500,2243036250,1656091500,4425256500,6276936750,20170845915,16473184875,44346561000,(-11868333020),578702250,1046141250,209511101,10473574125,142614201,419397045,11904376350,27168784490]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr43,Bfr74,Bfr75],[2,4004892,854490,630892,37628410,1685812,2391214,6275499,11070158,30173054,(-4966790),220458,398530,150480,3989933,28215,14222031,7472298]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr33,Bfr39,Bfr34,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr44,Bfr77],[16,32039136,6835920,5047136,13486496,19129712,142203600,51346750,41772358,53323348,8431634,100058116,(-60353137),1763664,3188240,23487830,2031480,58398468]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr7,Bfr8,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr44,Bfr78,Bfr280,Bfr66],[4645,9301361670,1984553025,1465246670,39600600830,3915298370,5553594515,5308227035,88923203535,59036448195,(-6478457370),512013705,925585925,606674519,552393554,49989607040,1745282590,29567430995]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr47,Bfr3,Bfr5,Bfr34,Bfr35,Bfr11,Bfr28,Bfr29,Bfr30,Bfr46,Bfr36,Bfr78,Bfr280,Bfr68],[240,480587040,102538800,75707040,1114361024,202297440,286945680,753059880,165232712,1944655004,(-281288891),26454960,47823600,25101996,478791960,1405247476,14361588,376529940]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr2,Bfr3,Bfr5,Bfr7,Bfr8,Bfr9,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr44,Bfr78,Bfr66],[485,971186310,207213825,152991310,2830271875,408809410,579869395,554249755,7555513960,2405575895,4096777540,(-497963960),53461065,96643525,16378217,37011912,3228194120,2345160585]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr3,Bfr5,Bfr7,Bfr8,Bfr35,Bfr10,Bfr28,Bfr29,Bfr30,Bfr46,Bfr78,Bfr68,Bfr79,Bfr281],[103,206251938,44006235,32490938,86819318,123147521,117706649,240183313,853514874,443279855,174870816,11353587,20524295,28162011,2481010744,422430165,58330728,1486624118]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr47,Bfr2,Bfr3,Bfr5,Bfr33,Bfr34,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr36,Bfr68,Bfr76],[2,4004892,854490,630892,11020728,13406747,1685812,2391214,5510963,4746427,1529072,15364856,(-3179840),220458,398530,2460861,5510963,507870]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr6,Bfr7,Bfr45,Bfr8,Bfr27,Bfr10,Bfr11,Bfr84,Bfr28,Bfr29,Bfr16,Bfr17],[43,86105178,18371535,13564178,464432449,36244958,1460350,49139669,9458855,222552182,9458855,232011037,358695212,85155452,(-87284270),4739847,51411101,8568395]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr45,Bfr34,Bfr81,Bfr35,Bfr10,Bfr11,Bfr83,Bfr84,Bfr85,Bfr86,Bfr17],[168,336410928,71777160,52994928,917195344,141608208,200861976,20025105,10899744,7545325,894236750,561514122,869055127,20025105,1074563327,(-382610020),18518472,33476520]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr276,Bfr25,Bfr3,Bfr5,Bfr45,Bfr88,Bfr81,Bfr35,Bfr10,Bfr11,Bfr83,Bfr84,Bfr89,Bfr90,Bfr17],[24,48058704,10253880,7570704,125837552,20229744,28694568,2666091,10899744,1142783,133327738,76712814,122269229,2666091,157336933,54918092,2645496,4782360]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr100,Bfr95,Bfr289,Bfr30,Bfr54,Bfr73,Bfr103,Bfr41],[6,12014676,2563470,83743968,56753130,20422292,15364856,7173642,1523610,6856698,22667711,661374,1892676,1195590,39904144,37652994,106035700,53017850]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr100,Bfr95,Bfr289,Bfr30,Bfr54,Bfr73,Bfr103,Bfr41,Bfr43],[6,12014676,2563470,79934943,9521220,25500992,20443556,7173642,6856698,27746411,661374,1892676,1195590,19589344,37652994,146665300,42860450,761805]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr7,Bfr100,Bfr95,Bfr289,Bfr30,Bfr54,Bfr73,Bfr103,Bfr41,Bfr44],[12,24029352,5126940,159869886,3806340,56080684,45965812,14347284,13713396,56762497,1322748,3785352,2391180,18863888,75305988,288251900,90799600,1523610]⟩,⟨[Bfr275,Bfr1,Bfr23,Bfr47,Bfr3,Bfr5,Bfr106,Bfr35,Bfr100,Bfr95,Bfr289,Bfr30,Bfr97,Bfr54,Bfr107,Bfr108,Bfr32,Bfr290],[1,2002446,427245,5713609,842906,1195607,22918528,5777245,1269675,110229,315446,199265,1196799,11116683,12326285,1269675,253935,3428047]⟩,⟨[Bfr291,Bfr23,Bfr276,Bfr47,Bfr2,Bfr201,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr106,Bfr120,Bfr121,Bfr123,Bfr124,Bfr117],[1,427245,315446,13957278,20077284,16893928,842906,1195607,253935,1142783,1406929,7682428,2002446,7917146,110229,6275499,199265]⟩,⟨[Bfr291,Bfr23,Bfr276,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr120,Bfr121,Bfr123,Bfr124,Bfr125,Bfr17],[3,1281735,946338,41871834,2993215,1125575,10211146,7682428,3586821,761805,3428349,18826497,6007338,39116294,330687,26508925,1920607,597795]⟩,⟨[Bfr291,Bfr23,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr120,Bfr121,Bfr28,Bfr90,Bfr295,Bfr17,Bfr124],[3,1281735,41871834,2993215,1125575,10211146,7682428,3586821,761805,3428349,18826497,6007338,39116294,(-928546),330687,946338,597795,26508925]⟩,⟨[Bfr291,Bfr23,Bfr276,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr28,Bfr90,Bfr136,Bfr124,Bfr137,Bfr17],[3,1281735,946338,41871834,2993215,1125575,10211146,7682428,3586821,761805,3428349,18826497,(-928546),330687,39116294,26508925,(-6007338),597795]⟩]
private theorem Bfrk15:FQ.allOk 17 Bfrc15=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc16:List FQ.C:=[⟨[Bfr291,Bfr23,Bfr276,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr28,Bfr90,Bfr124,Bfr138,Bfr139,Bfr17],[3,1281735,946338,41871834,2993215,1125575,10211146,7682428,3586821,761805,3428349,18826497,(-928546),330687,26508925,(-37113848),2002446,597795]⟩,⟨[Bfr291,Bfr23,Bfr276,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr28,Bfr90,Bfr124,Bfr140,Bfr141,Bfr17],[3,1281735,946338,41871834,2993215,1125575,10211146,7682428,3586821,761805,3428349,18826497,(-928546),330687,26508925,33108956,6007338,597795]⟩,⟨[Bfr291,Bfr276,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr120,Bfr121,Bfr148,Bfr149,Bfr13,Bfr17,Bfr124],[3,946338,41871834,2993215,1125575,10211146,7682428,3586821,761805,3428349,18826497,6007338,39116294,1920607,330687,1281735,597795,26508925]⟩,⟨[Bfr291,Bfr1,Bfr276,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr150,Bfr152,Bfr148,Bfr149,Bfr13,Bfr17,Bfr182,Bfr73,Bfr297],[4,8009784,1261784,8100320,22290632,7110900,4782428,1015740,4571132,11808108,44021004,7681779,440916,1708980,797060,26545192,25101996,37835420]⟩,⟨[Bfr291,Bfr1,Bfr276,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr152,Bfr149,Bfr13,Bfr17,Bfr54,Bfr182,Bfr73,Bfr298],[1,2002446,315446,7681779,17141283,842906,1195607,253935,1142783,6275499,110229,427245,199265,16893928,6636298,6275499,7682428]⟩,⟨[Bfr291,Bfr1,Bfr276,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr88,Bfr150,Bfr148,Bfr149,Bfr13,Bfr17,Bfr54,Bfr182,Bfr98,Bfr305],[2,4004892,630892,7681130,18917710,5527026,2391214,507870,12550998,3841214,1920607,220458,854490,398530,18423000,13272596,2285566,16392212]⟩,⟨[Bfr291,Bfr1,Bfr276,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr148,Bfr149,Bfr13,Bfr17,Bfr109,Bfr73,Bfr182,Bfr305],[3,6007338,946338,15362909,28376565,10211146,7682428,3586821,761805,3428349,1920607,330687,1281735,597795,19952072,18826497,19908894,26508925]⟩,⟨[Bfr291,Bfr1,Bfr47,Bfr2,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr119,Bfr158,Bfr182,Bfr163,Bfr129,Bfr173,Bfr165,Bfr321],[3,6007338,15362909,29502140,1125575,10211146,7682428,3586821,761805,3428349,18826497,(-3714184),19908894,1281735,946338,330687,597795,26508925]⟩,⟨[Bfr291,Bfr1,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr106,Bfr9,Bfr158,Bfr182,Bfr166,Bfr323,Bfr173,Bfr167,Bfr54,Bfr80],[1,2002446,3183356,842906,1195607,253935,1142783,7682428,649,13957278,(-6359031),6636298,427245,315446,110229,199265,16893928,7681779]⟩,⟨[Bfr291,Bfr1,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr158,Bfr182,Bfr166,Bfr323,Bfr173,Bfr167,Bfr54,Bfr75,Bfr73,Bfr326],[1,2002446,13957278,17141283,842906,1195607,253935,1142783,7598247,6636298,427245,315446,110229,199265,16893928,6275499,6275499,13957927]⟩,⟨[Bfr291,Bfr1,Bfr47,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr39,Bfr158,Bfr182,Bfr166,Bfr323,Bfr173,Bfr167,Bfr54,Bfr73,Bfr327],[3,6007338,15362909,10211146,7682428,3586821,761805,3428349,26508925,(-3714184),19908894,1281735,946338,330687,597795,19952072,18826497,28376565]⟩,⟨[Bfr291,Bfr1,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr106,Bfr186,Bfr158,Bfr182,Bfr166,Bfr323,Bfr173,Bfr167,Bfr54,Bfr107,Bfr98],[1,2002446,13957278,3183356,842906,1195607,253935,7682428,6275499,1322748,6636298,427245,315446,110229,199265,16893928,13957927,1142783]⟩,⟨[Bfr291,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr158,Bfr182,Bfr166,Bfr323,Bfr173,Bfr167,Bfr109,Bfr73,Bfr329],[3,6007338,15362909,28376565,10211146,7682428,3586821,761805,3428349,(-3714184),19908894,1281735,946338,330687,597795,19952072,18826497,26508925]⟩,⟨[Bfr291,Bfr1,Bfr276,Bfr47,Bfr25,Bfr3,Bfr5,Bfr6,Bfr246,Bfr182,Bfr247,Bfr13,Bfr29,Bfr17,Bfr242,Bfr73,Bfr248,Bfr346],[1,2002446,315446,34281917,51671204,842906,1195607,253935,17141283,6636298,(-1589920),427245,110229,199265,9458855,3989933,20324639,1142783]⟩]
private theorem Bfrk16:FQ.allOk 17 Bfrc16=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc17:List FQ.C:=[⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr158,Bfr13,Bfr159,Bfr160,Bfr161,Bfr162],[20,73446200,276422480,109029388,39734056,64999412,84284844,81433264,37290820,5029100,42221020,48565560,75623344,51186868,11388020,1414380,28391243,28391243,6215060]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr158,Bfr163,Bfr170,Bfr160,Bfr171,Bfr164],[20,73446200,276422480,109029388,39734056,64999412,84284844,81433264,37290820,5029100,42221020,48565560,75623344,51186868,11388020,1414380,28391243,28391243,6215060]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr158,Bfr163,Bfr173,Bfr160,Bfr174,Bfr165],[20,73446200,276422480,109029388,39734056,64999412,84284844,81433264,37290820,5029100,42221020,48565560,75623344,51186868,11388020,1414380,28391243,28391243,6215060]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr158,Bfr174,Bfr163,Bfr173,Bfr160,Bfr165],[20,73446200,276422480,109029388,39734056,64999412,84284844,81433264,37290820,5029100,42221020,48565560,75623344,51186868,28391243,11388020,1414380,28391243,6215060]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr3,Bfr5,Bfr6,Bfr88,Bfr27,Bfr129,Bfr122,Bfr158,Bfr163,Bfr173,Bfr180,Bfr174,Bfr165,Bfr179,Bfr54,Bfr32],[18,66101580,244101359,2566422,33561738,2415139,78350737,10555255,530104840,15234128,(-184953734),10249218,1272942,166615195,166615195,5593554,244324398,275318721,2111051]⟩,⟨[Bfr127,Bfr1,Bfr24,Bfr2,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr186,Bfr122,Bfr158,Bfr175,Bfr187,Bfr173,Bfr160,Bfr167],[1,3672310,8845356,8160141,2277604,3080694,2938115,1864541,251455,2111051,4050648,5667741,4975768,292247,569401,3020122,70719,569401,310753]⟩,⟨[Bfr118,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr186,Bfr122,Bfr158,Bfr194,Bfr136,Bfr195,Bfr196,Bfr169,Bfr197,Bfr137],[3,17425652,29035631,6964478,6536741,5593623,754365,6333153,18091216,19972859,24037720,(-3678467),1708203,5127708,932259,212157,3572721,636471,(-11016930)]⟩,⟨[Bfr118,Bfr24,Bfr2,Bfr3,Bfr5,Bfr6,Bfr88,Bfr34,Bfr122,Bfr158,Bfr181,Bfr194,Bfr195,Bfr196,Bfr169,Bfr197,Bfr138,Bfr139,Bfr198],[6,34851304,58071262,855474,11187246,1508730,18376392,12666306,48075440,(-33503898),13073482,3416406,1864518,424314,27118301,1272942,(-2910796),7344620,19972859]⟩,⟨[Bfr118,Bfr24,Bfr2,Bfr26,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr186,Bfr122,Bfr158,Bfr195,Bfr196,Bfr197,Bfr138,Bfr139,Bfr199,Bfr200],[3,17425652,45226681,16191050,6964478,6536741,5593623,754365,6333153,10927251,24037720,(-3678467),932259,212157,636471,(-1455398),3672310,1708203,1864518]⟩,⟨[Bfr118,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr186,Bfr120,Bfr122,Bfr158,Bfr194,Bfr195,Bfr196,Bfr169,Bfr197,Bfr141],[3,17425652,29035631,6964478,6536741,5593623,754365,6333153,18091216,19972859,5889222,24037720,(-3678467),1708203,932259,212157,3572721,636471,5127708]⟩,⟨[Bfr277,Bfr1,Bfr23,Bfr278,Bfr2,Bfr26,Bfr3,Bfr5,Bfr7,Bfr8,Bfr9,Bfr49,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr43,Bfr50],[2,4004892,854490,630892,13737487,21585673,1685812,2391214,2285566,30730399,9751053,20314800,16765172,128756,(-5719190),220458,398530,253935,20314800]⟩,⟨[Bfr277,Bfr1,Bfr23,Bfr278,Bfr2,Bfr3,Bfr5,Bfr7,Bfr51,Bfr8,Bfr35,Bfr10,Bfr11,Bfr28,Bfr29,Bfr30,Bfr43,Bfr66,Bfr53],[4,8009784,1708980,1261784,3805734,3371624,4782428,4571132,41087779,2954480,39004212,14028238,257512,(-11438380),440916,797060,507870,40629600,41087779]⟩,⟨[Bfr277,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr49,Bfr95,Bfr96,Bfr288,Bfr30,Bfr54,Bfr73,Bfr37,Bfr50,Bfr102],[1,2002446,427245,13957328,17141283,842906,1195607,253935,1142783,7682428,110229,(-3841214),315446,199265,16893928,6275499,7682428,7682428,21640355]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr128,Bfr129,Bfr130,Bfr123,Bfr131,Bfr117,Bfr293],[2,854490,630892,27914556,16105898,14734044,13113334,11427522,2391214,507870,2285566,4183666,4004892,28567716,1872547,220458,18917710,398530,13856900]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr128,Bfr129,Bfr123,Bfr131,Bfr117,Bfr294],[1,427245,315446,13957278,5617641,562761,1749381,4684120,3841214,1195607,253935,1142783,2091833,2002446,3048576,110229,3841214,199265,2434285]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr128,Bfr129,Bfr130,Bfr123,Bfr131,Bfr17,Bfr293],[2,854490,630892,27914556,16105898,14734044,13113334,11427522,2391214,507870,2285566,4183666,4004892,28567716,1872547,220458,18917710,398530,13856900]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr27,Bfr128,Bfr129,Bfr123,Bfr131,Bfr125,Bfr17,Bfr294],[1,427245,315446,13957278,6608559,4353814,3510908,1195607,253935,1142783,2275389,2850296,2002446,1066740,110229,2850296,165153,199265,4085815]⟩,⟨[Bfr292,Bfr23,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr128,Bfr129,Bfr28,Bfr90,Bfr296,Bfr17,Bfr131],[2,854490,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,4004892,11939436,1148231,220458,630892,398530,10603570]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr28,Bfr90,Bfr142,Bfr131,Bfr143,Bfr17],[2,854490,630892,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,1148231,220458,11939436,10603570,(-4004892),398530]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr28,Bfr90,Bfr131,Bfr144,Bfr145,Bfr17],[2,854490,630892,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,1148231,220458,10603570,(-10604472),1334964,398530]⟩]
private theorem Bfrk17:FQ.allOk 18 Bfrc17=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc18:List FQ.C:=[⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr28,Bfr90,Bfr131,Bfr146,Bfr141,Bfr17],[2,854490,630892,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,1148231,220458,10603570,7934544,4004892,398530]⟩,⟨[Bfr292,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr149,Bfr85,Bfr13,Bfr17,Bfr131,Bfr273,Bfr143],[2,630892,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,220458,486857,854490,398530,10603570,(-11939436),(-4004892)]⟩,⟨[Bfr292,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr149,Bfr85,Bfr13,Bfr17,Bfr131,Bfr144,Bfr145],[2,630892,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,220458,486857,854490,398530,10603570,(-10604472),1334964]⟩,⟨[Bfr292,Bfr278,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr149,Bfr85,Bfr13,Bfr17,Bfr131,Bfr146,Bfr141],[2,630892,27914556,8314140,5020378,6419904,10341954,8656142,2391214,507870,2285566,4183666,220458,486857,854490,398530,10603570,7934544,4004892]⟩,⟨[Bfr292,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr149,Bfr85,Bfr13,Bfr17,Bfr131,Bfr109,Bfr311,Bfr73,Bfr273,Bfr143],[2,630892,27914556,8314140,10341954,8656142,2391214,507870,2285566,220458,486857,854490,398530,10603570,(-836712),(-10603570),12550998,(-11939436),(-4004892)]⟩,⟨[Bfr292,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr149,Bfr85,Bfr13,Bfr17,Bfr131,Bfr109,Bfr311,Bfr73,Bfr144,Bfr145],[2,630892,27914556,8314140,10341954,8656142,2391214,507870,2285566,220458,486857,854490,398530,10603570,(-836712),(-10603570),12550998,(-10604472),1334964]⟩,⟨[Bfr292,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr149,Bfr85,Bfr13,Bfr17,Bfr131,Bfr109,Bfr311,Bfr73,Bfr146,Bfr141],[2,630892,27914556,8314140,10341954,8656142,2391214,507870,2285566,220458,486857,854490,398530,10603570,(-836712),(-10603570),12550998,7934544,4004892]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr201,Bfr3,Bfr5,Bfr7,Bfr45,Bfr119,Bfr27,Bfr128,Bfr151,Bfr152,Bfr153,Bfr149,Bfr89,Bfr17],[1,427245,315446,13077436,20395597,11126299,842906,1195607,1142783,253935,5513694,253935,2002446,4633852,625907,10729648,110229,2428477,199265]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr201,Bfr3,Bfr5,Bfr7,Bfr45,Bfr119,Bfr27,Bfr128,Bfr151,Bfr152,Bfr153,Bfr155,Bfr29,Bfr17],[1,427245,315446,13077436,20395597,11126299,842906,1195607,1142783,253935,5513694,253935,2002446,4633852,625907,10729648,2097790,110229,199265]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr201,Bfr3,Bfr5,Bfr7,Bfr45,Bfr119,Bfr27,Bfr128,Bfr151,Bfr152,Bfr153,Bfr157,Bfr90,Bfr17],[1,427245,315446,13077436,20395597,11126299,842906,1195607,1142783,253935,5513694,253935,2002446,4633852,625907,10729648,2097790,110229,199265]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr119,Bfr121,Bfr158,Bfr13,Bfr288,Bfr168,Bfr159,Bfr169,Bfr162],[6,12014676,83743668,3735280,20422292,15364856,7173642,1523610,6856698,2251150,39904144,66217912,(-7428368),2563470,1892676,26508925,661374,26508925,1195590]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr119,Bfr121,Bfr158,Bfr13,Bfr288,Bfr159,Bfr169,Bfr168,Bfr162],[6,12014676,83743668,3735280,20422292,15364856,7173642,1523610,6856698,2251150,39904144,66217912,(-7428368),2563470,1892676,661374,26508925,26508925,1195590]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr119,Bfr121,Bfr158,Bfr172,Bfr163,Bfr296,Bfr170,Bfr169,Bfr164],[6,12014676,83743668,3735280,20422292,15364856,7173642,1523610,6856698,2251150,39904144,66217912,(-7428368),26508925,2563470,1892676,661374,26508925,1195590]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr119,Bfr121,Bfr158,Bfr163,Bfr296,Bfr170,Bfr169,Bfr172,Bfr164],[6,12014676,83743668,3735280,20422292,15364856,7173642,1523610,6856698,2251150,39904144,66217912,(-7428368),2563470,1892676,661374,26508925,26508925,1195590]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr201,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr121,Bfr158,Bfr163,Bfr318,Bfr173,Bfr169,Bfr178,Bfr165,Bfr320],[3,6007338,51721747,7982273,10211146,7682428,3586821,761805,3428349,11969799,52808782,(-3714184),1281735,946338,330687,18179419,18179419,597795,9849913]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr34,Bfr158,Bfr182,Bfr166,Bfr319,Bfr173,Bfr169,Bfr167,Bfr54,Bfr198],[6,12014676,83743668,3735280,20422292,15364856,7173642,1523610,23939598,6856698,(-7428368),39817788,2563470,1892676,661374,26508925,1195590,39904144,26508925]⟩,⟨[Bfr317,Bfr1,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr158,Bfr182,Bfr166,Bfr319,Bfr173,Bfr169,Bfr167,Bfr109,Bfr73,Bfr198],[6,12014676,83743668,3735280,20422292,15364856,7173642,1523610,6856698,(-7428368),39817788,2563470,1892676,661374,26508925,1195590,39904144,37652994,26508925]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr278,Bfr47,Bfr2,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr129,Bfr272,Bfr211,Bfr217,Bfr218,Bfr164],[6,12014676,2563470,1892676,59912824,1111576,10490002,54856706,2137582,7173642,1523610,6856698,7979866,23803632,23830844,(-31810710),3444693,661374,1195590]⟩,⟨[Bfr292,Bfr1,Bfr47,Bfr2,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr129,Bfr272,Bfr211,Bfr219,Bfr13,Bfr288,Bfr220,Bfr165],[6,12014676,59912824,1111576,10490002,54856706,2137582,7173642,1523610,6856698,7979866,23803632,23830844,(-31810710),3444693,2563470,1892676,661374,1195590]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr129,Bfr272,Bfr211,Bfr229,Bfr296,Bfr230,Bfr162,Bfr73,Bfr249,Bfr54],[1,2002446,427245,7681779,1776427,8525334,1195607,253935,1142783,1046130,3841214,(-3841214),330687,315446,110229,199265,6275499,2434285,1529072]⟩]
private theorem Bfrk18:FQ.allOk 18 Bfrc18=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc19:List FQ.C:=[⟨[Bfr292,Bfr1,Bfr23,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr129,Bfr211,Bfr229,Bfr296,Bfr230,Bfr162,Bfr73,Bfr109,Bfr311],[2,4004892,854490,27914556,8314140,10341954,8656142,2391214,507870,2285566,7934544,(-10603570),1148231,630892,220458,398530,12550998,(-836712),(-10603570)]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr47,Bfr2,Bfr25,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr129,Bfr211,Bfr229,Bfr296,Bfr230,Bfr162,Bfr98,Bfr108],[2,4004892,854490,27914556,8314140,836712,10341954,8656142,2391214,507870,12550998,7934544,(-10603570),1148231,630892,220458,398530,2285566,10603570]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr2,Bfr48,Bfr3,Bfr5,Bfr45,Bfr27,Bfr129,Bfr211,Bfr247,Bfr13,Bfr29,Bfr17,Bfr54,Bfr32,Bfr241],[54,108132084,17034084,726267126,606820911,899029880,45516924,64562778,10284141,101531152,1587910200,(-973135146),(-140707452),23071230,5952366,10760310,810740960,3428349,1717096890]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr25,Bfr201,Bfr3,Bfr5,Bfr211,Bfr246,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr32,Bfr73,Bfr248,Bfr345],[1,2002446,315446,30600307,74209054,4507570,842906,1195607,1269675,21648853,9175648,(-4129270),427245,110229,199265,253935,10592243,17912704,3428047]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr3,Bfr5,Bfr6,Bfr45,Bfr211,Bfr271,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr54,Bfr32,Bfr73,Bfr249],[3780,7569245880,1192385880,1886436776,3186184680,4519394460,182858245,537031625,1736953775,9629213873,67075969482,(-9483805150),1614986100,416665620,753221700,63859047840,239984430,21321541920,29876692543]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr3,Bfr5,Bfr6,Bfr88,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr54,Bfr32,Bfr108,Bfr345],[100,200244600,31544600,761140645,84290600,119560700,12751289,727690786,571376100,1526775460,1431676320,(-285414110),42724500,11022900,19926500,1689392800,12642211,250563895,113281498]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr3,Bfr5,Bfr6,Bfr45,Bfr88,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr54,Bfr108,Bfr346],[246,492601716,77599716,2381887090,207354876,294119322,24541377,37926633,981523518,1013676665,2344996884,2267816416,(-466973586),105102270,27116334,49019190,4155906288,733959744,281124618]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr25,Bfr201,Bfr3,Bfr5,Bfr34,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr251,Bfr347,Bfr250,Bfr348],[30,60073380,9463380,2972814276,2998145806,25287180,35868210,94132485,1632743370,3464575680,(-654700380),12817350,3306870,5977950,59848995,544254280,481486310,60700278,113782506]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr48,Bfr3,Bfr5,Bfr34,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr54,Bfr36,Bfr347,Bfr250,Bfr105],[18,36044028,5678028,90649954,15172308,21520926,56479491,23132552,115651078,258225312,(-51472710),7690410,1984122,3586770,190041478,35909397,114049226,2285415,84940444]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr25,Bfr3,Bfr5,Bfr34,Bfr211,Bfr246,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr251,Bfr349,Bfr327],[6,12014676,1892676,86557526,60503840,5057436,7173642,18826497,2813858,40466852,45445504,(-9539520),2563470,661374,1195590,11969799,2813858,1523610,62380846]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr48,Bfr3,Bfr5,Bfr34,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr54,Bfr36,Bfr261,Bfr262],[12,24029352,3785352,164819207,7180794,10114872,14347284,37652994,68674210,183605736,172150208,(-34315140),5126940,1322748,2391180,234886563,23939598,1687227,1523610]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr25,Bfr201,Bfr3,Bfr5,Bfr34,Bfr122,Bfr245,Bfr211,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr36,Bfr267,Bfr268],[6,12014676,1892676,2511450,46015090,5057436,7173642,18826497,57859928,58242302,159928062,126704704,(-24775620),2563470,661374,1195590,11969799,22416894,1523610]⟩,⟨[Bfr292,Bfr1,Bfr278,Bfr47,Bfr2,Bfr3,Bfr5,Bfr7,Bfr211,Bfr246,Bfr187,Bfr247,Bfr13,Bfr29,Bfr17,Bfr109,Bfr311,Bfr73,Bfr250],[6,12014676,1892676,83743668,17413778,5057436,7173642,6856698,23128658,53438110,86075104,(-17157570),2563470,661374,1195590,(-112388872),15510608,37652994,761805]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr278,Bfr47,Bfr201,Bfr3,Bfr5,Bfr45,Bfr34,Bfr119,Bfr27,Bfr245,Bfr211,Bfr246,Bfr187,Bfr157,Bfr86,Bfr17],[9,18022014,3845205,2839014,97832899,22230671,7586154,10760463,2285415,10285047,1790589,11372936,25497188,67404043,29162789,92546016,18880110,992061,1793385]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr278,Bfr47,Bfr201,Bfr3,Bfr5,Bfr45,Bfr119,Bfr27,Bfr245,Bfr211,Bfr246,Bfr187,Bfr90,Bfr270,Bfr32,Bfr17],[162,324396252,69213690,51102252,1533578365,541857170,136550772,193688334,30852423,275643381,212712329,645223013,1805234368,426650864,2104656960,17857098,422122356,10285047,32280930]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr278,Bfr47,Bfr25,Bfr48,Bfr3,Bfr5,Bfr34,Bfr211,Bfr246,Bfr187,Bfr90,Bfr270,Bfr36,Bfr347,Bfr250,Bfr17],[6,12014676,2563470,1892676,48916112,60147538,1903170,5057436,7173642,18826497,23128658,36024332,86075104,661374,17157570,11969799,17413778,761805,1195590]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr278,Bfr47,Bfr48,Bfr3,Bfr5,Bfr34,Bfr245,Bfr211,Bfr187,Bfr90,Bfr270,Bfr36,Bfr261,Bfr262,Bfr54,Bfr17],[12,24029352,5126940,3785352,164819207,7180794,10114872,14347284,37652994,68674210,183605736,172150208,1322748,34315140,23939598,1687227,1523610,234886563,2391180]⟩,⟨[Bfr292,Bfr1,Bfr23,Bfr278,Bfr47,Bfr25,Bfr3,Bfr5,Bfr34,Bfr122,Bfr245,Bfr211,Bfr187,Bfr90,Bfr270,Bfr36,Bfr267,Bfr268,Bfr17],[6,12014676,2563470,1892676,46015090,2511450,5057436,7173642,18826497,103875018,58242302,159928062,126704704,661374,24775620,11969799,22416894,1523610,1195590]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr245,Bfr272,Bfr211,Bfr246,Bfr273,Bfr143,Bfr220,Bfr30],[24,10253880,7570704,247532990,49071390,169556737,3305327,28694568,6094440,27426792,31919464,14430849,73010833,(-61637750),17067542,(-69786448),(-48058704),2645496,4782360]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr245,Bfr272,Bfr211,Bfr246,Bfr144,Bfr145,Bfr220,Bfr30],[24,10253880,7570704,247532990,49071390,169556737,3305327,28694568,6094440,27426792,31919464,14430849,73010833,(-61637750),17067542,(-53766880),16019568,2645496,4782360]⟩,⟨[Bfr292,Bfr23,Bfr278,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr27,Bfr245,Bfr272,Bfr211,Bfr246,Bfr146,Bfr141,Bfr220,Bfr30],[24,10253880,7570704,247532990,49071390,169556737,3305327,28694568,6094440,27426792,31919464,14430849,73010833,(-61637750),17067542,21727744,48058704,2645496,4782360]⟩]
private theorem Bfrk19:FQ.allOk 18 Bfrc19=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc20:List FQ.C:=[⟨[Bfr127,Bfr24,Bfr2,Bfr25,Bfr48,Bfr190,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr128,Bfr181,Bfr175,Bfr142,Bfr191,Bfr192,Bfr160,Bfr189],[6,82926744,33104772,6112868,19103868,659926,16287571,15432097,11187246,1508730,12666306,14569668,22033860,7546045,3416406,43928952,1864518,424314,7145442,1272942]⟩,⟨[Bfr127,Bfr24,Bfr2,Bfr190,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr27,Bfr128,Bfr181,Bfr193,Bfr175,Bfr142,Bfr191,Bfr192,Bfr160,Bfr177],[30,414633720,178253280,15907998,56221119,51943749,55936230,7543650,63331530,210181500,142908840,110169300,29243945,17093612,17082030,194185920,9322590,2121570,35727210,6364710]⟩,⟨[Bfr127,Bfr24,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr8,Bfr27,Bfr186,Bfr128,Bfr122,Bfr181,Bfr188,Bfr142,Bfr191,Bfr192,Bfr180,Bfr189],[2,26206184,8936314,5869141,5583983,3729082,502910,4222102,16229120,6252464,6020698,7344620,1436064,857999,1138802,9670936,621506,141438,1243012,1563116]⟩,⟨[Bfr312,Bfr1,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr181,Bfr13,Bfr313,Bfr159,Bfr160,Bfr161,Bfr162],[4,8009784,55829112,16628280,10040756,12839808,16090984,12719360,4782428,1015740,4571132,8367332,15869088,4592924,1708980,1261784,440916,5301785,5301785,797060]⟩,⟨[Bfr312,Bfr1,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr181,Bfr163,Bfr314,Bfr170,Bfr160,Bfr171,Bfr164],[4,8009784,55829112,16628280,10040756,12839808,16090984,12719360,4782428,1015740,4571132,8367332,15869088,4592924,1708980,1261784,440916,5301785,5301785,797060]⟩,⟨[Bfr312,Bfr1,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr181,Bfr163,Bfr315,Bfr173,Bfr160,Bfr174,Bfr165],[4,8009784,55829112,16628280,10040756,12839808,16090984,12719360,4782428,1015740,4571132,8367332,15869088,4592924,1708980,1261784,440916,5301785,5301785,797060]⟩,⟨[Bfr312,Bfr1,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr129,Bfr181,Bfr174,Bfr163,Bfr315,Bfr173,Bfr160,Bfr165],[4,8009784,55829112,16628280,10040756,12839808,16090984,12719360,4782428,1015740,4571132,8367332,15869088,4592924,5301785,1708980,1261784,440916,5301785,797060]⟩,⟨[Bfr312,Bfr1,Bfr47,Bfr2,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr39,Bfr8,Bfr27,Bfr181,Bfr175,Bfr322,Bfr187,Bfr173,Bfr160,Bfr167],[1,2002446,10072243,6488091,281092,4022746,3179840,1195607,253935,1142783,3885035,1793517,2689672,371224,427245,315446,694770,110229,742691,199265]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr119,Bfr158,Bfr181,Bfr194,Bfr334,Bfr136,Bfr195,Bfr196,Bfr169,Bfr197,Bfr137,Bfr198],[6,83743668,3735280,5057436,7173642,1523610,6856698,2251150,39904144,(-38158080),15364856,2563470,1892676,7522680,1195590,661374,24524803,1984122,(-12014676),17677477]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr34,Bfr9,Bfr158,Bfr193,Bfr334,Bfr136,Bfr195,Bfr196,Bfr197,Bfr137,Bfr199,Bfr200],[3,27323067,11843676,10211146,7682428,3586821,761805,1289484,2138865,14548767,(-3714184),9976036,946338,3761340,597795,330687,992061,(-6007338),1281735,2141928]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr119,Bfr158,Bfr181,Bfr194,Bfr334,Bfr195,Bfr196,Bfr169,Bfr197,Bfr138,Bfr139,Bfr198],[6,83743668,3735280,5057436,7173642,1523610,6856698,2251150,39904144,(-38158080),15364856,2563470,1892676,1195590,661374,24524803,1984122,(-3517788),4004892,17677477]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr88,Bfr34,Bfr158,Bfr334,Bfr195,Bfr196,Bfr197,Bfr138,Bfr139,Bfr199,Bfr200,Bfr54,Bfr335],[6,83743668,3735280,20422292,15364856,7173642,1523610,23939598,6856698,(-7428368),1892676,1195590,661374,26508925,(-3517788),4004892,2563470,4283856,39904144,24524803]⟩,⟨[Bfr333,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr8,Bfr106,Bfr9,Bfr158,Bfr322,Bfr195,Bfr196,Bfr138,Bfr139,Bfr199,Bfr200,Bfr54,Bfr336,Bfr80],[1,3183356,842906,1195607,253935,1142783,7682428,649,13957278,(-6359031),315446,199265,110229,(-586298),667482,427245,398530,16893928,646133,7681779]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr7,Bfr158,Bfr322,Bfr195,Bfr196,Bfr138,Bfr139,Bfr199,Bfr200,Bfr54,Bfr336,Bfr75,Bfr73,Bfr326],[1,13957278,17141283,842906,1195607,253935,1142783,7598247,315446,199265,110229,(-586298),667482,427245,398530,16893928,646133,6275499,6275499,13957927]⟩,⟨[Bfr333,Bfr47,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr39,Bfr158,Bfr322,Bfr195,Bfr196,Bfr138,Bfr139,Bfr199,Bfr200,Bfr54,Bfr336,Bfr73,Bfr327],[3,15362909,10211146,7682428,3586821,761805,3428349,26508925,(-3714184),946338,597795,330687,(-1758894),2002446,1281735,1195590,19952072,1938399,18826497,28376565]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr5,Bfr6,Bfr106,Bfr186,Bfr158,Bfr322,Bfr195,Bfr196,Bfr138,Bfr139,Bfr199,Bfr200,Bfr54,Bfr336,Bfr107,Bfr98],[1,13957278,3183356,842906,1195607,253935,7682428,6275499,1322748,315446,199265,110229,(-586298),667482,427245,398530,16893928,646133,13957927,1142783]⟩]
private theorem Bfrk20:FQ.allOk 19 Bfrc20=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc21:List FQ.C:=[⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr158,Bfr334,Bfr195,Bfr196,Bfr197,Bfr138,Bfr139,Bfr199,Bfr200,Bfr109,Bfr73,Bfr335],[6,83743668,3735280,20422292,15364856,7173642,1523610,6856698,(-7428368),1892676,1195590,661374,26508925,(-3517788),4004892,2563470,4283856,39904144,37652994,24524803]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr158,Bfr322,Bfr195,Bfr196,Bfr138,Bfr139,Bfr199,Bfr200,Bfr109,Bfr73,Bfr336,Bfr329],[3,15362909,28376565,10211146,7682428,3586821,761805,3428349,(-3714184),946338,597795,330687,(-1758894),2002446,1281735,1195590,19952072,18826497,1938399,26508925]⟩,⟨[Bfr333,Bfr47,Bfr2,Bfr3,Bfr4,Bfr5,Bfr6,Bfr34,Bfr119,Bfr9,Bfr120,Bfr158,Bfr193,Bfr194,Bfr334,Bfr195,Bfr196,Bfr169,Bfr197,Bfr141],[3,32747607,10420890,10211146,7682428,3586821,761805,3428349,2845572,9124227,2245998,(-3714184),8553250,1281735,946338,597795,330687,3423663,992061,3761340]⟩]
private theorem Bfrk21:FQ.allOk 19 Bfrc21=true:=by decide +kernel
@[reducible] private noncomputable def Bfrc22:List FQ.C:=[⟨[Bfr330,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr128,Bfr181,Bfr13,Bfr175,Bfr331,Bfr142,Bfr191,Bfr192,Bfr160,Bfr189],[4,55829112,16628280,10040756,12839808,16090984,12719360,4782428,1015740,4571132,8367332,8009784,4592924,585847,1123133,1261784,23878872,797060,440916,3979037,1322748]⟩,⟨[Bfr330,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr39,Bfr27,Bfr128,Bfr158,Bfr175,Bfr331,Bfr142,Bfr191,Bfr192,Bfr160,Bfr177],[3,40171451,12697791,4582963,7419153,14776030,12247312,3586821,761805,3428349,1700383,6275499,6007338,5415584,1281735,946338,17455992,597795,330687,3423663,992061]⟩,⟨[Bfr330,Bfr47,Bfr2,Bfr25,Bfr48,Bfr3,Bfr4,Bfr5,Bfr6,Bfr7,Bfr27,Bfr9,Bfr128,Bfr158,Bfr188,Bfr332,Bfr142,Bfr191,Bfr192,Bfr180,Bfr189],[1,13073883,3484888,871360,2496144,4834886,3991980,1195607,253935,1142783,1797368,883395,2002446,1624280,427245,315446,5547292,199265,110229,398530,1073378]⟩]
private theorem Bfrk22:FQ.allOk 20 Bfrc22=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG32_aux_1_63:MixRules62 .aux 32 ⟨17666459,17809038,-16728228,5583983,8237592,-13820975,-952758,0,3672310,27642099,251455,2111051,-7575330,1864541,569401,0,70719⟩ 310753:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 1 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pos av ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 3 ζ h.q.hc h.q.hL h.b0 h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x1 d1x0 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 5 ζ h.q.hc h.q.hL h.b0 h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 6 ζ h.q.hc h.q.hL h.b0 h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pos h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz av ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ez ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 0 ζ h.q.hc h.q.hL h.q.hi h.q.hr h.b0 h.cz h.pay.pole.1 un ue ay ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
      ·rcases step53 p (62) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 r (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 1 ζ h.q.hc h.q.hL h.b0 h.cz h.oddLimit re ut ar z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 13 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d4x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x3 d4x0 d5x0 d5x1 vr
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 2 ζ h.q.hc h.q.hL h.b0 h.cz h.pay.pole.1 h.oddLimit un ue ez ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 14 ζ h.q.hc h.q.hL h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d4x0 d5x0 d6x0
         ·rcases step53 p (88) with d7x0|d7x0
          ·rcases step53 w (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 1 h.q.hv.1 ez z0x0 d1x0 d5x0 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 15 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d6x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz re ut ez erz z0x0 z0x1 d0x1 d2x0 d6x0 d7x0
     ·rcases step53 a (2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3 d3x0
      ·rcases step53 k (8) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 17 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.limit ut ez erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
       ·rcases step53 p (88) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 18 ζ h.q.hc h.q.hL h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d4x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 20 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.limit h.pay.pole.1 ut ez ezr erz z0x1 d0x1 d3x0 d4x0 d5x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.pay.pole.1 h.pay.floor un av rb ezr erz z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 22 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 3 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz um ut rb ez ezr erz hz.hw z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 5 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 6 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 8 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 Bfrk10 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 27 ζ h.q.hL h.q.hi h.q.hK h.b0 h.so h.cz h.pay.pos ut uv uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 28 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 5 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 29 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d1x2 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (17) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 6 ζ h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg ie z0x0 z0x1 d1x2 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 7 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm ie z0x0 z0x1 d1x2 d2x0 d3x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 30 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk11 31 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 0 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 8 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 9 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d0x2 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 11 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut av cm hg ie ef gr z0x0 z0x2 d0x1 d0x2 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 12 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 13 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 14 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 16 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hk hL wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 18 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 19 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk13 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hk wax1 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax1 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      rcases step53 w (10) with d3x0|d3x0
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 0 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut hg hk wax1 wax3 d0x0 d2x0 d2x3 d3x0 d4x0 d5x0
        ·have vr:=hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie hk wax0 wax1 wax3 d1x0 d2x3 d5x0 d5x5
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 4 ζ h.q.hc h.q.he.1 h.b0 h.cz h.pay.pos um av hg ie hk wax1 wax3 d0x0 d2x0 d2x3 d3x0 d4x1 d4x2
      ·rcases step53 k (5) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 2 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hs g0x0 wax1 wax3 d2x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d2x3 d3x0 d4x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 5 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 1 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs rv lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 2 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm ie hs lmu g0x0 y2 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 g0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 6 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk lmu2 g0x0 y2 y d0x0 d1x0 d2x1
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 7 ζ h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos um ut ie hk hs lmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 8 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hk y2 y d1x0 d2x0 d2x1 d3x0 d3x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur cm ie hk lmu2 y2 y d0x0 d1x0 d2x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 2 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (22) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 1 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3
      ·rcases step53 w (42) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d4x0
     ·rcases step53 k (21) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 5 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax2 d0x2 d2x1 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos uv high.eq g0x0 wax0 wax2 d0x2 d2x0 d2x1 d2x2 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 7 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos un av lm high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x1 d2x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 9 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0
     ·rcases step53 p (79) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 10 ζ h.q.hc h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 2 h.q.hv.2 ie high.eq g0x0 wax0 d1x3 d2x0 d3x0 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 11 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d2x0 d3x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 12 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 13 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 19 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 20 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y y2
theorem mixG32_aux_2_63:MixRules62 .aux 32 ⟨17141283,17984189,-16893928,6359680,7598247,-13957328,-1322748,0,2002446,50,253935,1142783,-6636298,1195607,427245,315446,110229⟩ 199265:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 8 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 9 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pos av ezr erz z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 h.cz h.limit h.pay.pos ut ez z0x0 z0x1 d0x1 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk14 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 0 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz ut ezr erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x2 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 2 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 3 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut ez ezr erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.floor un av ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz un av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ue ez ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases step53 p (62) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 r (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 10 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 e (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 11 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d6x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 0 h.q.he.1 h.q.hv.2 z0x0 d1x0 d2x3 d3x0 d4x0 d4x1 vr
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hr h.b0 h.cz h.pay.pole.1 un ue ay ezr erz z0x0 z0x1 d0x1 d2x3 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 h.oddLimit un ez ezr erz z0x0 z0x1 d0x1 d2x3 d4x0 d5x0
       ·rcases step53 e (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 13 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d3x0 d4x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 1 h.q.hv.1 ez z0x0 d1x0 d4x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz re ut ez erz z0x0 z0x1 d0x1 d2x0 d5x0 d6x0
     ·rcases step53 k (8) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 15 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit re ut ez ezr erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0
      ·rcases step53 p (87) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 16 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 un ue ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0 d5x0
        ·rcases step53 p (88) with d6x0|d6x0
         ·rcases step53 r (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 19 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d3x0 d5x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut ez erz z0x0 z0x1 d0x1 d2x0 d4x0 d7x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d0x1 d2x0 d5x0 d6x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 21 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 h.pay.floor un av ezr erz hz.hw z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.floor ut rb ez ezr erz az hz.hw z0x0 z0x1 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1 d0x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 13 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 0 d3x1 d4x0
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 27 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz uk ez z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d5x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 Bfrk12 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 28 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pos h.pay.pole.1 un uk cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 29 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases step53 r (38) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x1 d0x0 d1x1 d2x0
    ·rcases step53 r (38) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x1 d0x0 d1x0 d1x2 d2x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·obtain ⟨d1x0,d1x1,d1x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
    rcases hf with d2x0|d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 30 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 17 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk15 31 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 d0x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk17 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
  ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases hf with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 2 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x2 d0x1 d0x2 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases step53 k (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 3 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d0x2 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 4 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 her z0x2 d0x1 d0x2 d2x0 d3x0 d4x0 d5x0
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 0 h.q.he.2 hg hw d1x0 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 5 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um ef z0x0 z0x2 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 1 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x2 d0x0 d0x1 d0x2 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 2 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x2 d0x0 d0x1 d0x2 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 3 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x2 d0x0 d0x1 d0x2 d1x0 d3x0 d3x1
     ·rcases step53 r (33) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 1 hg d0x0 d1x0 d2x1 d2x3 d3x0
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases splitGap53 h.q.hp (by decide) (16) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 1 h.q.he.2 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d0x2 d2x0 d2x5 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 4 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d0x2 d1x0 d2x0 d2x1 d2x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 5 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d0x2 d1x0 d2x0 d2x1 d2x5 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 6 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d0x2 d1x0 d2x0 d2x1 d2x5 d4x0 d4x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x2 d0x0 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk hL hX wax1 d0x0 d2x0 d2x1
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d1x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      rcases splitGap53 h.q.hp (by decide) (7) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 14 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv hk g0x0 wax1 wax2 wax3 d2x3 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av hs lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av hs lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 7 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re un av hs lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 15 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 8 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·rcases step53 k (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 2 h.q.hv.1 h.b0 h.so d6x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 10 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d7x0 d7x1
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 16 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk22 0 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk22 1 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re av cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 Bfrk22 2 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hk lmu xmu g0x0 y2 y d0x0 d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 1 g0x0 d2x0
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 8 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 9 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu2 g0x0 y2 y d1x0 d2x1 d3x0 d3x1
     ·rcases nearDiv53 nuq2 with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 10 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uv hk hs lmu2 xmu2 y2 y d0x0 d1x0 d2x0 d2x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 11 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 12 ζ h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk xmu y2 y d2x0 d2x1 d3x0 d3x1 d4x0 d5x1 d6x0
         ·rcases h.uCases with d7x0|⟨d7x0,d7x1,d7x2,d7x3,d7x4⟩
          ·rcases step53 i (0) with d8x0|d8x0
           ·rcases step53 k (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f5 Bfrk5 2 h.q.hv.1 h.b0 h.so d6x0 d8x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 13 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d2x0 d2x1 d3x0 d3x1 d4x0 d5x1 d6x0 d7x0 d9x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 14 ζ h.q.he.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 re hk xmu y2 y d2x0 d2x1 d3x0 d3x1 d4x0 d5x1 d7x0 d8x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk20 15 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk ur hk xmu y2 y d2x0 d2x1 d3x0 d3x1 d4x0 d5x1 d7x0 d7x1
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk21 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d2x0 d2x1 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 2 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk21 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d2x0 d2x1 d3x0 d3x1 d4x0 d4x5 d5x1 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 Bfrk21 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ue cm hk rv lmu2 xmu2 y2 y d0x0 d1x0 d2x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases step53 r (31) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 4 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases splitGap53 h.q.hp (by decide) (15) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f2 Bfrk1 3 h.q.he.2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 Bfrk7 0 h.q.hv.1 h.q.hv.2 h.b0 h.so ie hw wax0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 Bfrk8 5 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d1x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 18 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 Bfrk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk18 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax1 wax2 d0x2 d1x0 d3x0 d3x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d1x1 d1x2
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases step53 w (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 2 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz h.pay.floor av hg high.eq wax0 wax1 wax2 d0x2 d1x0 d2x1 d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.q.hp (by decide) (10) with d5x0|d5x0
        ·rcases splitGap53 h.modT (by decide) (2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 3 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.cz high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x1 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 Bfrk16 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos high.w2 g0x0 wax0 wax1 wax2 d0x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 4 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos h.pay.floor high.eq high.w5 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d4x0 d5x0
       ·rcases splitGap53 h.modT (by decide) (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 5 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos um lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x1 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 6 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.pos h.pay.floor um lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d4x2 d5x0
     ·rcases step53 p (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 7 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x2 d2x3 d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 8 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x2 d2x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x3
    ·rcases h.mains60 high with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 Bfrk0 2 d1x4 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 12 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x5 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 3 h.q.he.2 h.q.hi high.w2 d1x0 d1x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 4 ie high.w2 d1x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 4 ie high.w2 d1x0 d1x1 d2x1
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     obtain ⟨d0x0,d0x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 Bfrk6 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 19 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 Bfrk19 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsPointG32Aux63
