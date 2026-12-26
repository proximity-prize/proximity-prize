import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17491843 (.sub (.v 0) (.v 1))) (.mul 17867274 (.v 1))) (.mul (-16783322) (.v 2))) (.mul 3998760 (.v 3))) (.mul 9868150 (.sub (.v 4) (.v 5)))) (.mul (-13866311) (.v 6))) (.mul (-2823186) (.sub (.v 7) (.v 5)))) (.mul 448575 (.v 8))) (.mul 252280 (.v 9))) (.mul 1836973 (.v 10))) (.mul 538224 (.v 11))) (.mul 355293 (.v 12))) (.mul 235265 (.v 13))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr16:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr17:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 6))
private noncomputable def fr18:FQ.R:=.le (.sub (.mul 2 (.v 6)) (.mul 2 (.v 0))) (.v 7)
private noncomputable def fr19:FQ.R:=.le (.v 6) (.add (.v 4) (.v 0))
private noncomputable def fr20:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.k 512)
private noncomputable def fr21:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 6))) (.v 7)) (.v 5)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr22:FQ.R:=.le (.neg (.k 512)) (.v 11)
private noncomputable def fr23:FQ.R:=.le (.mul (-2) (.k 512)) (.v 12)
private noncomputable def fr24:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr26:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr27:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr29:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 512)
private noncomputable def fr30:FQ.R:=.le (.mul (-4) (.k 512)) (.v 13)
private noncomputable def fr31:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr34:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr35:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr36:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr37:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr38:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr39:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr40:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr43:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr44:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr47:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr48:FQ.R:=.le (.add (.sub (.v 2) (.mul 2 (.v 1))) (.k 1)) (.v 0)
private noncomputable def fr49:FQ.R:=.le (.v 0) (.sub (.v 2) (.mul 2 (.v 1)))
private noncomputable def fr50:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr51:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr52:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr53:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr54:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr55:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 14)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr56:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr57:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr58:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr59:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 512))
private noncomputable def fr60:FQ.R:=.le (.mul (-8) (.k 512)) (.v 13)
private noncomputable def fr61:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr62:FQ.R:=.le (.mul (-12) (.k 512)) (.v 13)
private noncomputable def fr63:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr64:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr65:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr66:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fr67:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr68:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17491843 (.sub (.v 0) (.v 1))) (.mul 17867274 (.v 1))) (.mul (-16783322) (.v 2))) (.mul 3998760 (.v 3))) (.mul 9868150 (.sub (.v 4) (.v 5)))) (.mul (-13866311) (.v 6))) (.mul (-2823186) (.sub (.v 7) (.v 5)))) (.mul 448575 (.v 8))) (.mul 27732771 (.v 6))) (.mul 252280 (.v 9))) (.mul 1836973 (.v 10))) (.mul (-5336112) (.v 11))) (.mul 538224 (.v 12))) (.mul 355293 (.v 13))) (.mul 235265 (.v 14))) (.k 0)
private noncomputable def fr69:FQ.R:=.le (.neg (.k 512)) (.v 12)
private noncomputable def fr70:FQ.R:=.le (.mul (-2) (.k 512)) (.v 13)
private noncomputable def fr71:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.sub (.v 11) (.k 512)) (.v 8)
private noncomputable def fr73:FQ.R:=.le (.k 512) (.v 11)
private noncomputable def fr74:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr75:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr76:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr78:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr80:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr81:FQ.R:=.le (.mul (-12) (.k 512)) (.v 14)
private noncomputable def fr82:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr83:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr84:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr85:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 512))) (.v 14)
private noncomputable def fr86:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr87:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr88:FQ.R:=.le (.mul 5 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr89:FQ.R:=.le (.mul (-4) (.k 512)) (.v 14)
private noncomputable def fr90:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr91:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr92:FQ.R:=.le (.neg (.k 512)) (.v 13)
private noncomputable def fr93:FQ.R:=.le (.v 16) (.k 512)
private noncomputable def fr94:FQ.R:=.le (.mul (-5) (.k 512)) (.v 14)
private noncomputable def fr95:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr96:FQ.R:=.le (.v 15) (.k 512)
private noncomputable def fr97:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr98:FQ.R:=.le (.v 16) (.mul 2 (.k 512))
private noncomputable def fr99:FQ.R:=.le (.mul 2 (.k 512)) (.v 12)
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.k 512)) (.v 14)
private noncomputable def fr101:FQ.R:=.le (.v 15) (.mul 2 (.k 512))
private noncomputable def fr102:FQ.R:=.le (.v 16) (.mul 3 (.k 512))
private noncomputable def fr103:FQ.R:=.le (.k 512) (.v 13)
private noncomputable def fr104:FQ.R:=.le (.mul 9 (.k 512)) (.v 14)
private noncomputable def fr105:FQ.R:=.le (.v 15) (.mul 3 (.k 512))
private noncomputable def fr106:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr107:FQ.R:=.eq (.v 11) (.k 512)
private noncomputable def fr108:FQ.R:=.le (.mul 4 (.k 512)) (.v 12)
private noncomputable def fr109:FQ.R:=.le (.mul 3 (.k 512)) (.v 13)
private noncomputable def fr110:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 12)
private noncomputable def fr111:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 512))) (.v 13)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 512)) (.v 11)
private noncomputable def fr113:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 16))) (.v 14)
private noncomputable def fr114:FQ.R:=.le (.sub (.v 15) (.k 512)) (.v 12)
private noncomputable def fr115:FQ.R:=.le (.sub (.v 15) (.mul 2 (.k 512))) (.v 13)
private noncomputable def fr116:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 15))) (.v 14)
private noncomputable def fr117:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr118:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr119:FQ.R:=.le (.k 512) (.v 6)
private noncomputable def fr120:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr121:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 4))
private noncomputable def fr122:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 512))
private noncomputable def fr123:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 512))
private noncomputable def fr124:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr125:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr126:FQ.R:=.le (.mul (-9) (.k 512)) (.v 14)
private noncomputable def fr127:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 3 (.k 512))
private noncomputable def fr128:FQ.R:=.le (.v 4) (.k 460)
private noncomputable def fr129:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 512))
private noncomputable def fr131:FQ.R:=.le (.mul (-6) (.k 512)) (.v 14)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 230))
private noncomputable def fr133:FQ.R:=.le (.add (.k 460) (.k 1)) (.v 4)
private noncomputable def fr134:FQ.R:=.le (.mul 2 (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr135:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr136:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr137:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr138:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 512))
private noncomputable def fr139:FQ.R:=.le (.mul (-3) (.k 512)) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.k 512) (.v 7)
private noncomputable def fr141:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 4))
private noncomputable def fr142:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 5 (.k 512))
private noncomputable def fr143:FQ.R:=.le (.sub (.v 4) (.v 5)) (.mul 2 (.k 178))
private noncomputable def fr144:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 5)
private noncomputable def fr145:FQ.R:=.le (.v 4) (.k 358)
private noncomputable def fr146:FQ.R:=.le (.mul 2 (.add (.k 178) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr147:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 512))
private noncomputable def fr148:FQ.R:=.le (.mul 0 (.k 512)) (.v 14)
private noncomputable def fr149:FQ.R:=.le (.add (.k 358) (.k 1)) (.v 4)
private noncomputable def fr150:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 179))
private noncomputable def fr151:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr152:FQ.R:=.le (.v 2) (.k 1)
private noncomputable def fr153:FQ.R:=.le (.k 512) (.v 4)
private noncomputable def fr154:FQ.R:=.eq (.v 3) (.sub (.add (.mul 2 (.v 4)) (.v 5)) (.v 1))
private noncomputable def fr155:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 3))) (.mul 5 (.k 512))
private noncomputable def fr156:FQ.R:=.le (.sub (.v 1) (.v 2)) (.mul 2 (.k 179))
private noncomputable def fr157:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr158:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 3))
private noncomputable def fr159:FQ.R:=.le (.mul 2 (.add (.k 179) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr160:FQ.R:=.le (.v 7) (.k 666)
private noncomputable def fr161:FQ.R:=.le (.add (.k 666) (.k 1)) (.v 7)
private noncomputable def fr162:FQ.R:=.le (.v 3) (.k 333)
private noncomputable def fr163:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr164:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 3)
private noncomputable def fr165:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr166:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr167:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 512))
private noncomputable def fr168:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr169:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr170:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 170))
private noncomputable def fr171:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr173:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr174:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr175:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr176:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr177:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr178:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr179:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr180:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr181:FQ.R:=.le (.mul (-8) (.k 512)) (.v 14)
private noncomputable def fr182:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr183:FQ.R:=.le (.mul 8 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr184:FQ.R:=.eq (.v 11) (.mul 2 (.k 512))
private noncomputable def fr185:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr186:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 512))
private noncomputable def fr187:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 512))
private noncomputable def fr188:FQ.R:=.le (.mul 11 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr189:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr190:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr191:FQ.R:=.le (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 5))))
private noncomputable def fr192:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 5)) (.v 6)) (.v 2))
private noncomputable def fr193:FQ.R:=.eq (.v 5) (.mul 2 (.k 512))
private noncomputable def fr194:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 6))
private noncomputable def fr195:FQ.R:=.le (.v 2) (.k 682)
private noncomputable def fr196:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr197:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 341))
private noncomputable def fr198:FQ.R:=.le (.add (.k 682) (.k 1)) (.v 4)
private noncomputable def fr199:FQ.R:=.le (.mul 2 (.add (.k 341) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr200:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr201:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr202:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr203:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr204:FQ.R:=.le (.add (.mul 3 (.sub (.v 7) (.v 0))) (.v 4)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 6))))
private noncomputable def fr205:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 6)) (.v 7)) (.v 3))
private noncomputable def fr206:FQ.R:=.eq (.v 6) (.mul 2 (.k 512))
private noncomputable def fr207:FQ.R:=.le (.mul 11 (.k 512)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr208:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr209:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr210:FQ.R:=.le (.v 2) (.k 725)
private noncomputable def fr211:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 3)
private noncomputable def fr212:FQ.R:=.eq (.v 11) (.mul 3 (.k 512))
private noncomputable def fr213:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr214:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 512))
private noncomputable def fr215:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 512))
private noncomputable def fr216:FQ.R:=.le (.mul 17 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr217:FQ.R:=.le (.mul 4 (.k 512)) (.v 11)
private noncomputable def fr218:FQ.R:=.le (.mul 4 (.k 512)) (.v 8)
private noncomputable def fr219:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490731 (.sub (.v 0) (.v 1))) (.mul 17867645 (.v 1))) (.mul (-16783673) (.v 2))) (.mul 4003096 (.v 3))) (.mul 9864103 (.sub (.v 4) (.v 5)))) (.mul (-13866599) (.v 6))) (.mul (-2820666) (.sub (.v 7) (.v 5)))) (.mul 431926 (.v 8))) (.mul 252285 (.v 9))) (.mul 1835228 (.v 10))) (.mul 527383 (.v 11))) (.mul 361712 (.v 12))) (.mul 235055 (.v 13))) (.k 0)
private noncomputable def fr220:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17490731 (.sub (.v 0) (.v 1))) (.mul 17867645 (.v 1))) (.mul (-16783673) (.v 2))) (.mul 4003096 (.v 3))) (.mul 9864103 (.sub (.v 4) (.v 5)))) (.mul (-13866599) (.v 6))) (.mul (-2820666) (.sub (.v 7) (.v 5)))) (.mul 431926 (.v 8))) (.mul 7203980 (.v 6))) (.mul 252285 (.v 9))) (.mul 1835228 (.v 10))) (.mul (-5310117) (.v 11))) (.mul 527383 (.v 12))) (.mul 361712 (.v 13))) (.mul 235055 (.v 14))) (.k 0)
private noncomputable def fr221:FQ.R:=.le (.add (.k 512) (.v 6)) (.v 4)
private noncomputable def fr222:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr223:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr224:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr225:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr226:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr227:FQ.R:=.le (.v 9) (.k 1653)
private noncomputable def fr228:FQ.R:=.le (.add (.k 1653) (.k 1)) (.v 9)
private noncomputable def fr229:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr230:FQ.R:=.le (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3)) (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 4))))
private noncomputable def fr231:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr232:FQ.R:=.le (.v 2) (.k 341)
private noncomputable def fr233:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 4)
private noncomputable def fr234:FQ.R:=.eq (.v 4) (.mul 2 (.k 512))
private noncomputable def fr235:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 340))
private noncomputable def fr236:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 0))
private noncomputable def fr237:FQ.R:=.eq (.v 3) (.mul 2 (.k 512))
private noncomputable def fr238:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 0)) (.v 2)) (.v 1)) (.v 4))
private noncomputable def fr239:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 0) (.v 1))
private noncomputable def fr240:FQ.R:=.le (.v 0) (.k 682)
private noncomputable def fr241:FQ.R:=.le (.v 3) (.k 725)
private noncomputable def fr242:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 8)) (.v 3))
private noncomputable def fr243:FQ.R:=.eq (.v 7) (.mul 2 (.k 512))
private noncomputable def fr244:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr245:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr246:FQ.R:=.le (.add (.k 725) (.k 1)) (.v 2)
private noncomputable def fr247:FQ.R:=.le (.v 6) (.k 832)
private noncomputable def fr248:FQ.R:=.le (.v 5) (.k 1365)
private noncomputable def fr249:FQ.R:=.eq (.v 6) (.sub (.add (.mul 2 (.v 9)) (.v 10)) (.v 3))
private noncomputable def fr250:FQ.R:=.le (.mul 5 (.v 6)) (.add (.add (.sub (.add (.mul 4 (.v 9)) (.mul 4 (.v 3))) (.mul 2 (.v 5))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr251:FQ.R:=.eq (.v 9) (.mul 2 (.k 512))
private noncomputable def fr252:FQ.R:=.le (.mul 11 (.k 512)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6)))
private noncomputable def fr253:FQ.R:=.le (.v 8) (.k 0)
private noncomputable def fr254:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr255:FQ.R:=.le (.v 7) (.k 832)
private noncomputable def fr256:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 18 (.v 8))) (.mul 10 (.v 4))) (.v 7)
private noncomputable def fr257:FQ.R:=.le (.add (.k 1365) (.k 1)) (.v 4)
private noncomputable def fr258:FQ.R:=.le (.add (.k 1365) (.k 1)) (.v 7)
private noncomputable def fr259:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr260:FQ.R:=.le (.v 7) (.k 1365)
private noncomputable def fr261:FQ.R:=.le (.add (.k 832) (.k 1)) (.v 9)
private noncomputable def fr262:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17496592 (.sub (.v 0) (.v 1))) (.mul 17865690 (.v 1))) (.mul (-16781823) (.v 2))) (.mul 4002486 (.v 3))) (.mul 9863192 (.sub (.v 4) (.v 5)))) (.mul (-13865078) (.v 6))) (.mul (-2811703) (.sub (.v 7) (.v 5)))) (.mul 424846 (.v 8))) (.mul 252257 (.v 9))) (.mul 1844428 (.v 10))) (.mul 527271 (.v 11))) (.mul 362991 (.v 12))) (.mul 234309 (.v 13))) (.k 0)
private noncomputable def fr263:FQ.R:=.le (.v 3) (.k 144)
private noncomputable def fr264:FQ.R:=.le (.v 9) (.k 2009)
private noncomputable def fr265:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 512)
private noncomputable def fr266:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr267:FQ.R:=.le (.v 2) (.k 144)
private noncomputable def fr268:FQ.R:=.le (.v 6) (.k 2009)
private noncomputable def fr269:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr270:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr271:FQ.R:=.le (.v 3) (.k 143)
private noncomputable def fr272:FQ.R:=.le (.add (.k 2009) (.k 1)) (.v 9)
private noncomputable def fr273:FQ.R:=.le (.add (.k 143) (.k 1)) (.v 3)
private noncomputable def fr274:FQ.R:=.le (.add (.k 144) (.k 1)) (.v 3)
private noncomputable def fr275:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17496592 (.sub (.v 0) (.v 1))) (.mul 17865690 (.v 1))) (.mul (-16781823) (.v 2))) (.mul 4002486 (.v 3))) (.mul 9863192 (.sub (.v 4) (.v 5)))) (.mul (-13865078) (.v 6))) (.mul (-2811703) (.sub (.v 7) (.v 5)))) (.mul 424846 (.v 8))) (.mul 50 (.v 6))) (.mul 252257 (.v 9))) (.mul 1844428 (.v 10))) (.mul (-5306785) (.v 11))) (.mul 527271 (.v 12))) (.mul 362991 (.v 13))) (.mul 234309 (.v 14))) (.k 0)
private noncomputable def fr276:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr277:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr278:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr279:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr280:FQ.R:=.le (.v 1) (.k 1)
private noncomputable def fr281:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 0))
private noncomputable def fr282:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr283:FQ.R:=.le (.mul 2 (.add (.k 340) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr284:FQ.R:=.le (.v 15) (.k 0)
private noncomputable def fr285:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr286:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr287:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr288:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1790044105 (.sub (.v 0) (.v 1))) (.mul 1773050284 (.v 1))) (.mul (-1665436117) (.v 2))) (.mul 345977566 (.v 3))) (.mul 1030038372 (.sub (.v 4) (.v 5)))) (.mul (-1376015833) (.v 6))) (.mul (-430725405) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 25034378 (.v 9))) (.mul 167221836 (.v 10))) (.mul 15000000000 (.v 11))) (.mul 1170533 (.v 12))) (.mul 52536119 (.v 13))) (.mul 25133492 (.v 14))) (.k 0)
private noncomputable def fr289:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr290:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr291:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr292:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr293:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr294:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr295:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr296:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr297:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr298:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr299:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr300:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.sub (.k 1) (.v 6))) (.v 2)) (.mul 2 (.v 0)))))
private noncomputable def fr301:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.mul 2 (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul 2 (.v 7)))))
private noncomputable def fr302:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr303:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.mul 2 (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def fr304:FQ.R:=.le (.k 0) (.add (.mul 6 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul 12 (.v 7))) (.mul 8 (.v 4))) (.mul 10 (.sub (.k 1) (.v 6)))) (.mul 3 (.v 6))) (.v 0)) (.k 8))))
private noncomputable def fr305:FQ.R:=.le (.k 0) (.add (.mul 12 (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15)))) (.mul 20 (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul 20 (.v 7))) (.mul 16 (.v 4))) (.mul 19 (.sub (.k 1) (.v 6)))) (.mul 7 (.v 6))) (.k 16))))
private noncomputable def fr306:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr307:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr308:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1790044105 (.sub (.v 0) (.v 1))) (.mul 1773050284 (.v 1))) (.mul (-1665436117) (.v 2))) (.mul 345977566 (.v 3))) (.mul 1030038372 (.sub (.v 4) (.v 5)))) (.mul (-1376015833) (.v 6))) (.mul (-430725405) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 2752031716 (.v 6))) (.mul 25034378 (.v 9))) (.mul 167221836 (.v 10))) (.mul (-388491912) (.v 11))) (.mul 15000000000 (.v 12))) (.mul 1170533 (.v 13))) (.mul 52536119 (.v 14))) (.mul 25133492 (.v 15))) (.k 0)
private noncomputable def fr309:FQ.R:=.le (.mul (-2) (.k 512)) (.v 14)
private noncomputable def fr310:FQ.R:=.le (.add (.mul (-12) (.k 512)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr311:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr312:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr313:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr314:FQ.R:=.le (.mul (-12) (.k 512)) (.v 15)
private noncomputable def fr315:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 512))) (.v 15)
private noncomputable def fr316:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr317:FQ.R:=.le (.mul (-4) (.k 512)) (.v 15)
private noncomputable def fr318:FQ.R:=.le (.neg (.k 512)) (.v 14)
private noncomputable def fr319:FQ.R:=.le (.v 17) (.k 512)
private noncomputable def fr320:FQ.R:=.le (.mul (-5) (.k 512)) (.v 15)
private noncomputable def fr321:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr322:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr323:FQ.R:=.le (.v 17) (.mul 2 (.k 512))
private noncomputable def fr324:FQ.R:=.le (.mul 2 (.k 512)) (.v 13)
private noncomputable def fr325:FQ.R:=.le (.mul 2 (.k 512)) (.v 15)
private noncomputable def fr326:FQ.R:=.le (.v 17) (.mul 3 (.k 512))
private noncomputable def fr327:FQ.R:=.le (.k 512) (.v 14)
private noncomputable def fr328:FQ.R:=.le (.mul 9 (.k 512)) (.v 15)
private noncomputable def fr329:FQ.R:=.le (.mul 4 (.k 512)) (.v 13)
private noncomputable def fr330:FQ.R:=.le (.mul 3 (.k 512)) (.v 14)
private noncomputable def fr331:FQ.R:=.le (.sub (.v 17) (.k 512)) (.v 13)
private noncomputable def fr332:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr333:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 17))) (.v 15)
private noncomputable def fr334:FQ.R:=.le (.sub (.v 16) (.k 512)) (.v 13)
private noncomputable def fr335:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr336:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 16))) (.v 15)
private noncomputable def fr337:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr338:FQ.R:=.le (.mul (-9) (.k 512)) (.v 15)
private noncomputable def fr339:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr340:FQ.R:=.le (.mul (-6) (.k 512)) (.v 15)
private noncomputable def fr341:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr342:FQ.R:=.le (.mul (-3) (.k 512)) (.v 15)
private noncomputable def fr343:FQ.R:=.le (.v 4) (.k 409)
private noncomputable def fr344:FQ.R:=.le (.add (.k 409) (.k 1)) (.v 4)
private noncomputable def fr345:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr346:FQ.R:=.le (.v 3) (.k 307)
private noncomputable def fr347:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def fr348:FQ.R:=.le (.add (.k 307) (.k 1)) (.v 3)
private noncomputable def fr349:FQ.R:=.le (.mul 0 (.k 512)) (.v 15)
private noncomputable def fr350:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr351:FQ.R:=.le (.mul (-8) (.k 512)) (.v 15)
private noncomputable def fr352:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr353:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 4 (.v 10))) (.mul 10 (.v 5))) (.mul 48 (.v 0))) (.k 28)) (.v 9)
private noncomputable def fr354:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr355:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr356:FQ.R:=.le (.v 9) (.k 4239)
private noncomputable def fr357:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 4)
private noncomputable def fr358:FQ.R:=.eq (.v 7) (.k 512)
private noncomputable def fr359:FQ.R:=.le (.mul 7 (.k 512)) (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5)))
private noncomputable def fr360:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 8)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 8)))) (.mul 2 (.v 6))
private noncomputable def fr361:FQ.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 3) (.v 4))
private noncomputable def fr362:FQ.R:=.le (.v 6) (.k 4239)
private noncomputable def fr363:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr364:FQ.R:=.le (.add (.k 4239) (.k 1)) (.v 9)
private noncomputable def fr365:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr366:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr367:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr368:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1865435965 (.sub (.v 0) (.v 1))) (.mul 1747946257 (.v 1))) (.mul (-1641628520) (.v 2))) (.mul 484701530 (.v 3))) (.mul 871754878 (.sub (.v 4) (.v 5)))) (.mul (-1356449388) (.v 6))) (.mul (-7576514) (.sub (.v 7) (.v 5)))) (.mul 396340163 (.v 8))) (.mul 24678674 (.v 9))) (.mul 366179461 (.v 10))) (.mul 3471623153 (.v 11))) (.mul 47180442 (.v 12))) (.mul 4876016 (.v 13))) (.mul 9664837 (.v 14))) (.mul 34221813 (.v 15))) (.k 0)


private noncomputable def fr371:FQ.R:=.le (.mul 2 (.k 512)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))


private noncomputable def fr374:FQ.R:=.le (.v 16) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr375:FQ.R:=.le (.v 3) (.sub (.v 16) (.mul 2 (.v 7)))
private noncomputable def fr376:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr377:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.v 16) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr378:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr379:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr380:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 16)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr381:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 16))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr382:FQ.R:=.le (.v 7) (.neg (.k 16))
private noncomputable def fr383:FQ.R:=.le (.add (.neg (.k 16)) (.k 1)) (.v 7)
private noncomputable def fr384:FQ.R:=.le (.v 16) (.k 3)
private noncomputable def fr385:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 16)
private noncomputable def fr386:FQ.R:=.le (.add (.neg (.k 16)) (.k 1)) (.v 5)
private noncomputable def fr387:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 16))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 16)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr388:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 512))
private noncomputable def fr389:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))

private noncomputable def fr391:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr392:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr393:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 512))
private noncomputable def fr394:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 63))
private noncomputable def fr395:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 512))
private noncomputable def fr396:FQ.R:=.le (.mul 2 (.add (.k 63) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr397:FQ.R:=.le (.v 4) (.k 128)
private noncomputable def fr398:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr399:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr400:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 4)
private noncomputable def fr401:FQ.R:=.le (.add (.sub (.v 16) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr402:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr403:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr404:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr405:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr406:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 512))
private noncomputable def fr407:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr408:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1865435965 (.sub (.v 0) (.v 1))) (.mul 1747946257 (.v 1))) (.mul (-1641628520) (.v 2))) (.mul 484701530 (.v 3))) (.mul 871754878 (.sub (.v 4) (.v 5)))) (.mul (-1356449388) (.v 6))) (.mul (-7576514) (.sub (.v 7) (.v 5)))) (.mul 396340163 (.v 8))) (.mul 2712898826 (.v 6))) (.mul 24678674 (.v 9))) (.mul 366179461 (.v 10))) (.mul (-803652539) (.v 11))) (.mul 3471623153 (.v 12))) (.mul 47180442 (.v 13))) (.mul 4876016 (.v 14))) (.mul 9664837 (.v 15))) (.mul 34221813 (.v 16))) (.k 0)
private noncomputable def fr409:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 17)) (.v 6)) (.v 9)
private noncomputable def fr410:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 17)
private noncomputable def fr411:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr412:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 16)
private noncomputable def fr413:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr414:FQ.R:=.le (.mul (-6) (.k 512)) (.v 16)

private noncomputable def fr416:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr417:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 17)) (.add (.v 7) (.v 4))
private noncomputable def fr418:FQ.R:=.le (.mul 2 (.k 512)) (.v 0)
private noncomputable def fr419:FQ.R:=.eq (.v 0) (.k 512)
private noncomputable def fr420:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 281))
private noncomputable def fr421:FQ.R:=.le (.mul 2 (.add (.k 281) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr422:FQ.R:=.le (.v 3) (.k 230)
private noncomputable def fr423:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 3)
private noncomputable def fr424:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def fr425:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 512)


private noncomputable def fr428:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr429:FQ.R:=.le (.v 18) (.k 512)
private noncomputable def fr430:FQ.R:=.le (.mul (-2) (.k 512)) (.v 16)
private noncomputable def fr431:FQ.R:=.le (.mul 0 (.k 512)) (.v 16)
private noncomputable def fr432:FQ.R:=.le (.mul 3 (.k 512)) (.v 16)
private noncomputable def fr433:FQ.R:=.le (.mul 15 (.k 512)) (.v 16)
private noncomputable def fr434:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr435:FQ.R:=.le (.k 512) (.v 0)
private noncomputable def fr436:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr437:FQ.R:=.le (.v 1) (.k 512)
private noncomputable def fr438:FQ.R:=.le (.v 1) (.mul 2 (.k 512))
private noncomputable def fr439:FQ.R:=.le (.v 1) (.mul 3 (.k 512))
private noncomputable def fr440:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr441:FQ.R:=.le (.v 18) (.mul 2 (.k 512))
private noncomputable def fr442:FQ.R:=.le (.v 18) (.mul 3 (.k 512))
private noncomputable def fr443:FQ.R:=.le (.v 18) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr444:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr445:FQ.R:=.le (.v 7) (.k 170)
private noncomputable def fr446:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr447:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr448:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 7)
private noncomputable def fr449:FQ.R:=.le (.sub (.v 18) (.k 512)) (.v 13)
private noncomputable def fr450:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr451:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 18))) (.v 16)
private noncomputable def fr452:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 19))) (.v 15)
private noncomputable def fr453:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 17) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 19)
private noncomputable def fr454:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 19)
private noncomputable def fr455:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 19))) (.v 16)
private noncomputable def fr456:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def fr457:FQ.R:=.le (.v 19) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr458:FQ.R:=.le (.add (.mul (-4) (.k 512)) (.mul 2 (.v 17))) (.v 16)
private noncomputable def fr459:FQ.R:=.le (.mul 4 (.v 11)) (.v 17)


private noncomputable def fr462:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 17)) (.v 4))


private noncomputable def fr465:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 5 (.k 512))

private noncomputable def fr467:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 17)) (.v 0))
private noncomputable def fr468:FQ.R:=.le (.add (.mul 3 (.sub (.v 17) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr469:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)))) (.mul 2 (.v 9))
private noncomputable def fr470:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 17))
private noncomputable def fr471:FQ.R:=.le (.v 9) (.k 1679)
private noncomputable def fr472:FQ.R:=.le (.add (.k 1679) (.k 1)) (.v 9)
private noncomputable def fr473:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 17))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr474:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17)) (.k 0)
private noncomputable def fr475:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 17)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)

private noncomputable def fr477:FQ.R:=.le (.mul (-4) (.k 512)) (.v 16)
private noncomputable def fr478:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1768152009 (.sub (.v 0) (.v 1))) (.mul 1780391464 (.v 1))) (.mul (-1672322880) (.v 2))) (.mul 374013507 (.v 3))) (.mul 1007701024 (.sub (.v 4) (.v 5)))) (.mul (-1381707511) (.v 6))) (.mul (-277161092) (.sub (.v 7) (.v 5)))) (.mul 30648866 (.v 8))) (.mul 25137912 (.v 9))) (.mul 213482628 (.v 10))) (.mul 10000 (.v 11))) (.mul 51649531 (.v 12))) (.mul 9651048 (.v 13))) (.mul 40337128 (.v 14))) (.k 0)
private noncomputable def fr479:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr480:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1768152009 (.sub (.v 0) (.v 1))) (.mul 1780391464 (.v 1))) (.mul (-1672322880) (.v 2))) (.mul 374013507 (.v 3))) (.mul 1007701024 (.sub (.v 4) (.v 5)))) (.mul (-1381707511) (.v 6))) (.mul (-277161092) (.sub (.v 7) (.v 5)))) (.mul 30648866 (.v 8))) (.mul 272700282 (.v 6))) (.mul 25137912 (.v 9))) (.mul 213482628 (.v 10))) (.mul (-535472328) (.v 11))) (.mul 10000 (.v 12))) (.mul 51649531 (.v 13))) (.mul 9651048 (.v 14))) (.mul 40337128 (.v 15))) (.k 0)
private noncomputable def fr481:FQ.R:=.le (.add (.mul (-6) (.k 512)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr482:FQ.R:=.le (.mul 6 (.k 512)) (.v 15)
private noncomputable def fr483:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 512))
private noncomputable def fr484:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr485:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 18))) (.v 14)
private noncomputable def fr486:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr487:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 18))) (.v 15)
private noncomputable def fr488:FQ.R:=.le (.add (.mul (-3) (.k 512)) (.mul 3 (.v 17))) (.v 14)
private noncomputable def fr489:FQ.R:=.le (.add (.mul (-2) (.k 512)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr490:FQ.R:=.le (.mul 4 (.v 11)) (.v 18)
private noncomputable def fr491:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr492:FQ.R:=.le (.mul (-2) (.k 512)) (.v 15)
private noncomputable def fr493:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr494:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr495:FQ.R:=.eq (.v 4) (.mul 3 (.k 512))
private noncomputable def fr496:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 511))
private noncomputable def fr497:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr498:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr499:FQ.R:=.le (.v 4) (.k 1024)
private noncomputable def fr500:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 4)
private noncomputable def fr501:FQ.R:=.eq (.v 7) (.mul 3 (.k 512))
private noncomputable def fr502:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 16 (.k 512))
private noncomputable def fr503:FQ.R:=.le (.mul 2 (.add (.k 511) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr504:FQ.R:=.le (.v 8) (.k 1)
private noncomputable def fr505:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 5)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr506:FQ.R:=.le (.v 3) (.k 1024)
private noncomputable def fr507:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 3)
private noncomputable def fr508:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 3)
private noncomputable def fr509:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.k 0)
private noncomputable def fr510:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr511:FQ.R:=.eq (.v 5) (.mul 3 (.k 512))
private noncomputable def fr512:FQ.R:=.eq (.v 6) (.k 1)
private noncomputable def fr513:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 512))
private noncomputable def fr514:FQ.R:=.le (.mul 2 (.add (.k 512) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr515:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1791594112 (.sub (.v 0) (.v 1))) (.mul 1772573279 (.v 1))) (.mul (-1664926590) (.v 2))) (.mul 345922992 (.v 3))) (.mul 1029705196 (.sub (.v 4) (.v 5)))) (.mul (-1375621168) (.v 6))) (.mul (-431475292) (.sub (.v 7) (.v 5)))) (.mul 131029922 (.v 8))) (.mul 25027251 (.v 9))) (.mul 168021180 (.v 10))) (.mul 10000 (.v 11))) (.mul 52610867 (.v 12))) (.mul 25376411 (.v 13))) (.k 0)
private noncomputable def fr516:FQ.R:=.le (.v 9) (.k 2459)
private noncomputable def fr517:FQ.R:=.le (.v 14) (.k 3)
private noncomputable def fr518:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 14)
private noncomputable def fr519:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr520:FQ.R:=.le (.add (.k 2459) (.k 1)) (.v 9)
private noncomputable def fr521:FQ.R:=.le (.sub (.v 14) (.v 15)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr522:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def fr523:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1791594112 (.sub (.v 0) (.v 1))) (.mul 1772573279 (.v 1))) (.mul (-1664926590) (.v 2))) (.mul 345922992 (.v 3))) (.mul 1029705196 (.sub (.v 4) (.v 5)))) (.mul (-1375621168) (.v 6))) (.mul (-431475292) (.sub (.v 7) (.v 5)))) (.mul 131029922 (.v 8))) (.mul 1628822535 (.v 6))) (.mul 25027251 (.v 9))) (.mul 168021180 (.v 10))) (.mul (-386212303) (.v 11))) (.mul 10000 (.v 12))) (.mul 52610867 (.v 13))) (.mul 25376411 (.v 14))) (.k 0)
private noncomputable def fr524:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 95))
private noncomputable def fr525:FQ.R:=.le (.mul 4 (.add (.k 95) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr526:FQ.R:=.le (.v 3) (.k 554)
private noncomputable def fr527:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 512))
private noncomputable def fr528:FQ.R:=.le (.add (.k 554) (.k 1)) (.v 3)
private noncomputable def fr529:FQ.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 2) (.v 3))
private noncomputable def fr530:FQ.R:=.le (.k 3) (.v 5)
private noncomputable def fr531:FQ.R:=.le (.v 2) (.k 342)
private noncomputable def fr532:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 171))
private noncomputable def fr533:FQ.R:=.le (.add (.k 342) (.k 1)) (.v 4)
private noncomputable def fr534:FQ.R:=.le (.mul 2 (.add (.k 171) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr535:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.v 4)) (.v 8))
private noncomputable def fr536:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 170))
private noncomputable def fr537:FQ.R:=.le (.v 6) (.k 4213)
private noncomputable def fr538:FQ.R:=.le (.add (.k 4213) (.k 1)) (.v 9)
private noncomputable def fr539:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 170))
private noncomputable def fr540:FQ.R:=.eq (.v 5) (.k 512)
private noncomputable def fr541:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 6)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr542:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1774880742 (.sub (.v 0) (.v 1))) (.mul 1778147362 (.v 1))) (.mul (-1670199877) (.v 2))) (.mul 558127555 (.v 3))) (.mul 821839975 (.sub (.v 4) (.v 5)))) (.mul (-1379960510) (.v 6))) (.mul (-82056819) (.sub (.v 7) (.v 5)))) (.mul 235777788 (.v 8))) (.mul 25106149 (.v 9))) (.mul 224044042 (.v 10))) (.mul 133721999 (.v 11))) (.mul 51254573 (.v 12))) (.mul 44549383 (.v 13))) (.mul 6838068 (.v 14))) (.mul 22285333 (.v 15))) (.k 0)
private noncomputable def fr543:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 16)
private noncomputable def fr544:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1774880742 (.sub (.v 0) (.v 1))) (.mul 1778147362 (.v 1))) (.mul (-1670199877) (.v 2))) (.mul 558127555 (.v 3))) (.mul 821839975 (.sub (.v 4) (.v 5)))) (.mul (-1379960510) (.v 6))) (.mul (-82056819) (.sub (.v 7) (.v 5)))) (.mul 235777788 (.v 8))) (.mul 256076803 (.v 6))) (.mul 25106149 (.v 9))) (.mul 224044042 (.v 10))) (.mul (-734481054) (.v 11))) (.mul 133721999 (.v 12))) (.mul 51254573 (.v 13))) (.mul 44549383 (.v 14))) (.mul 6838068 (.v 15))) (.mul 22285333 (.v 16))) (.k 0)
private noncomputable def fr545:FQ.R:=.le (.v 3) (.k 256)
private noncomputable def fr546:FQ.R:=.le (.add (.k 256) (.k 1)) (.v 3)
private noncomputable def fr547:FQ.R:=.le (.k 512) (.v 3)
private noncomputable def fr548:FQ.R:=.le (.add (.mul 2 (.v 3)) (.v 4)) (.add (.v 2) (.v 1))
private noncomputable def fr549:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def fr550:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 0)) (.v 2))
private noncomputable def fr551:FQ.R:=.le (.v 1) (.k 513)
private noncomputable def fr552:FQ.R:=.le (.add (.k 513) (.k 1)) (.v 0)
private noncomputable def fr553:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 256))
private noncomputable def fr554:FQ.R:=.le (.mul 2 (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr555:FQ.R:=.eq (.v 17) (.k 1)
private noncomputable def fr556:FQ.R:=.le (.sub (.v 19) (.mul 2 (.k 512))) (.v 14)
private noncomputable def fr557:FQ.R:=.le (.mul 4 (.v 11)) (.v 19)
private noncomputable def fr558:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 2 (.k 512))
private noncomputable def fr559:FQ.R:=.le (.v 4) (.k 511)
private noncomputable def fr560:FQ.R:=.le (.add (.k 511) (.k 1)) (.v 4)
private noncomputable def fr561:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def fr562:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 17))
private noncomputable def fr563:FQ.R:=.le (.add (.k 341) (.k 1)) (.v 0)
private noncomputable def fr564:FQ.R:=.le (.sub (.v 0) (.v 1)) (.mul 2 (.k 170))
private noncomputable def fr565:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1754015519 (.sub (.v 0) (.v 1))) (.mul 1861176161 (.v 1))) (.mul (-1748795582) (.v 2))) (.mul 359080969 (.v 3))) (.mul 1085558767 (.sub (.v 4) (.v 5)))) (.mul (-1444623736) (.v 6))) (.mul (-275547253) (.sub (.v 7) (.v 5)))) (.mul 37660526 (.v 8))) (.mul 26282194 (.v 9))) (.mul 39313941 (.v 10))) (.mul 100 (.v 11))) (.mul 57411669 (.v 12))) (.mul 28916263 (.v 13))) (.mul 15297580 (.v 14))) (.k 0)
private noncomputable def fr566:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr567:FQ.R:=.le (.v 15) (.mul 2 (.v 4))
private noncomputable def fr568:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 2 (.k 512))
private noncomputable def fr569:FQ.R:=.le (.mul 3 (.k 512)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6)))
private noncomputable def fr570:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1754015519 (.sub (.v 0) (.v 1))) (.mul 1861176161 (.v 1))) (.mul (-1748795582) (.v 2))) (.mul 359080969 (.v 3))) (.mul 1085558767 (.sub (.v 4) (.v 5)))) (.mul (-1444623736) (.v 6))) (.mul (-275547253) (.sub (.v 7) (.v 5)))) (.mul 37660526 (.v 8))) (.mul 2889252472 (.v 6))) (.mul 26282194 (.v 9))) (.mul 39313941 (.v 10))) (.mul (-581672522) (.v 11))) (.mul 100 (.v 12))) (.mul 57411669 (.v 13))) (.mul 28916263 (.v 14))) (.mul 15297580 (.v 15))) (.k 0)
private noncomputable def fr571:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 511))
private noncomputable def fr572:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 6))) (.mul 3 (.k 512))
private noncomputable def fr573:FQ.R:=.le (.mul 2 (.add (.k 230) (.k 1))) (.sub (.v 4) (.v 5))
private noncomputable def fr574:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def fr575:FQ.R:=.le (.v 4) (.k 462)
private noncomputable def fr576:FQ.R:=.le (.add (.k 462) (.k 1)) (.v 4)
private noncomputable def fr577:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr578:FQ.R:=.eq (.v 2) (.sub (.add (.mul 2 (.v 3)) (.v 4)) (.v 1))
private noncomputable def fr579:FQ.R:=.le (.k 3) (.v 4)
private noncomputable def fr580:FQ.R:=.le (.add (.k 333) (.k 1)) (.v 0)
private noncomputable def fr581:FQ.R:=.le (.v 1) (.k 360)
private noncomputable def fr582:FQ.R:=.le (.add (.k 360) (.k 1)) (.v 4)
private noncomputable def fr583:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def fr584:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 9)) (.v 2))
private noncomputable def fr585:FQ.R:=.eq (.v 8) (.k 512)
private noncomputable def fr586:FQ.R:=.eq (.mul 4 (.add (.sub (.v 1) (.v 2)) (.v 5))) (.mul 6 (.k 512))
private noncomputable def fr587:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 1)) (.mul 4 (.v 5))) (.v 9)) (.v 4))) (.mul 4 (.v 7))) (.mul 10 (.v 3))) (.mul 48 (.v 0))) (.k 28)) (.v 6)
private noncomputable def fr588:FQ.R:=.le (.mul 2 (.add (.k 170) (.k 1))) (.sub (.v 2) (.v 4))
private noncomputable def fr589:FQ.R:=.le (.sub (.v 7) (.mul 2 (.v 3))) (.mul 4 (.k 170))
private noncomputable def fr590:FQ.R:=.le (.v 6) (.k 658)
private noncomputable def fr591:FQ.R:=.le (.v 9) (.k 1)
private noncomputable def fr592:FQ.R:=.le (.v 0) (.add (.k 1) (.sub (.v 0) (.v 1)))
private noncomputable def fr593:FQ.R:=.le (.add (.k 1) (.k 1)) (.v 0)
private noncomputable def fr594:FQ.R:=.le (.add (.v 0) (.v 1)) (.v 5)
private noncomputable def fr595:FQ.R:=.le (.add (.mul 3 (.sub (.v 10) (.v 0))) (.v 5)) (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 9))))
private noncomputable def fr596:FQ.R:=.eq (.v 9) (.k 512)
private noncomputable def fr597:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 6))) (.mul 6 (.k 512))
private noncomputable def fr598:FQ.R:=.le (.sub (.add (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 6))) (.v 10)) (.v 5))) (.mul 4 (.v 8))) (.mul 10 (.v 4))) (.mul 48 (.v 0))) (.k 28)) (.v 7)
private noncomputable def fr599:FQ.R:=.le (.sub (.v 8) (.mul 2 (.v 4))) (.mul 4 (.k 170))
private noncomputable def fr600:FQ.R:=.le (.v 7) (.k 658)
private noncomputable def fr601:FQ.R:=.le (.v 2) (.k 426)
private noncomputable def fr602:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 170))
private noncomputable def fr603:FQ.R:=.le (.v 9) (.k 658)
private noncomputable def fr604:FQ.R:=.le (.add (.k 426) (.k 1)) (.v 3)
private noncomputable def fr605:FQ.R:=.le (.v 3) (.k 426)
private noncomputable def fr606:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 171))
private noncomputable def fr607:FQ.R:=.le (.v 1) (.k 686)
private noncomputable def fr608:FQ.R:=.le (.mul 4 (.add (.k 171) (.k 1))) (.sub (.v 1) (.mul 2 (.v 0)))
private noncomputable def fr609:FQ.R:=.le (.add (.k 686) (.k 1)) (.v 1)
private noncomputable def fr610:FQ.R:=.le (.sub (.v 1) (.mul 2 (.v 0))) (.mul 4 (.k 171))
private noncomputable def fr611:FQ.R:=.le (.mul 4 (.add (.k 171) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr612:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771240425 (.sub (.v 0) (.v 1))) (.mul 1855431476 (.v 1))) (.mul (-1743360899) (.v 2))) (.mul 381649224 (.v 3))) (.mul 1058518359 (.sub (.v 4) (.v 5)))) (.mul (-1440151583) (.v 6))) (.mul (-279160715) (.sub (.v 7) (.v 5)))) (.mul 33699160 (.v 8))) (.mul 26200882 (.v 9))) (.mul 39192327 (.v 10))) (.mul 100 (.v 11))) (.mul 57701251 (.v 12))) (.mul 8571999 (.v 13))) (.mul 44074183 (.v 14))) (.k 0)
private noncomputable def fr613:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul 2 (.v 9)) (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)))) (.mul 15 (.sub (.k 1) (.v 6)))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.v 15) (.mul 3 (.sub (.k 1) (.v 6)))) (.v 6)) (.mul 4 (.v 7)))))
private noncomputable def fr614:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1771240425 (.sub (.v 0) (.v 1))) (.mul 1855431476 (.v 1))) (.mul (-1743360899) (.v 2))) (.mul 381649224 (.v 3))) (.mul 1058518359 (.sub (.v 4) (.v 5)))) (.mul (-1440151583) (.v 6))) (.mul (-279160715) (.sub (.v 7) (.v 5)))) (.mul 33699160 (.v 8))) (.mul 2880308165 (.v 6))) (.mul 26200882 (.v 9))) (.mul 39192327 (.v 10))) (.mul (-572392089) (.v 11))) (.mul 100 (.v 12))) (.mul 57701251 (.v 13))) (.mul 8571999 (.v 14))) (.mul 44074183 (.v 15))) (.k 0)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr46,fr47],[1,1]⟩,⟨[fr47,fr46],[1,1]⟩,⟨[fr418,fr419],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr280,fr47,fr281],[1,1,1]⟩,⟨[fr435,fr436,fr437],[4,1,1]⟩,⟨[fr435,fr436,fr438],[4,1,1]⟩,⟨[fr435,fr436,fr439],[4,1,1]⟩,⟨[fr280,fr552,fr553],[1,1,1]⟩,⟨[fr280,fr563,fr564],[1,1,1]⟩,⟨[fr592,fr593,fr281],[1,1,1]⟩,⟨[fr2,fr607,fr608],[2,1,1]⟩,⟨[fr46,fr609,fr610],[2,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr48,fr49],[1,1]⟩,⟨[fr371,fr425],[1,1]⟩,⟨[fr388,fr389],[1,1]⟩,⟨[fr389,fr388],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr24,fr236,fr237,fr238,fr239,fr240],[2,(-1),(-2),1,1,4]⟩,⟨[fr547,fr388,fr548,fr549,fr550,fr551],[12,1,6,(-6),2,10]⟩,⟨[fr547,fr578,fr465,fr579,fr580,fr581],[8,(-4),1,4,4,8]⟩]
private theorem frk5:FQ.allOk 5 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr152,fr153,fr154,fr155,fr156,fr157,fr158],[10,12,(-6),1,10,(-6),2]⟩,⟨[fr175,fr2,fr176,fr177,fr178,fr157],[2,1,1,1,(-3),1]⟩,⟨[fr152,fr153,fr154,fr155,fr157,fr158,fr156],[10,12,(-6),1,(-6),2,10]⟩,⟨[fr175,fr7,fr153,fr230,fr231,fr209,fr232],[7,6,8,2,3,3,12]⟩,⟨[fr175,fr3,fr190,fr7,fr230,fr234,fr235],[5,3,3,3,1,(-4),6]⟩,⟨[fr3,fr391,fr392,fr393,fr394],[4,4,4,1,4]⟩,⟨[fr175,fr3,fr190,fr7,fr230,fr495,fr496],[5,3,3,3,1,(-4),6]⟩,⟨[fr3,fr153,fr508,fr230,fr529,fr530,fr531],[3,4,3,1,2,3,8]⟩,⟨[fr175,fr7,fr153,fr230,fr231,fr209,fr539],[19,6,8,2,3,3,12]⟩]
private theorem frk6:FQ.allOk 6 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr3,fr190,fr37,fr191,fr192,fr193,fr194,fr195],[3,3,5,1,(-1),(-6),1,9]⟩,⟨[fr175,fr191,fr192,fr193,fr231,fr209,fr257,fr34],[7,2,12,16,3,3,12,6]⟩,⟨[fr175,fr37,fr191,fr192,fr176,fr193,fr231,fr195],[29,24,7,(-3),3,(-34),12,51]⟩,⟨[fr3,fr508,fr191,fr192,fr34,fr509],[3,3,1,2,1,2]⟩,⟨[fr175,fr190,fr192,fr176,fr511,fr178,fr512,fr513],[3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr2,fr192,fr540,fr231,fr541,fr209,fr529,fr34],[8,3,6,1,3,4,9,6]⟩]
private theorem frk7:FQ.allOk 7 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr20,fr21],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr15,fr16,fr117,fr3,fr118,fr119,fr120,fr121,fr122],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr117,fr3,fr118,fr119,fr120,fr121,fr123],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr15,fr16,fr117,fr3,fr118,fr119,fr121,fr127,fr128],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr203,fr204,fr205,fr206,fr207,fr208,fr209,fr210],[14,4,12,8,3,6,6,12]⟩,⟨[fr24,fr190,fr265,fr266,fr267,fr268,fr178,fr269,fr270],[5,42,(-25),1,60,2,(-42),80,140]⟩,⟨[fr24,fr190,fr265,fr266,fr386,fr268,fr178,fr269,fr270],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[fr15,fr16,fr117,fr3,fr118,fr119,fr121,fr558,fr559],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr15,fr16,fr3,fr118,fr119,fr120,fr121,fr558,fr561],[14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr568,fr21],[1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr7,fr15,fr16,fr3,fr17,fr18,fr19,fr569,fr21],[1,51,43,2,2,1,4,1,1]⟩]
private theorem frk8:FQ.allOk 8 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr57,fr15,fr16,fr1,fr3,fr17,fr140,fr141,fr142,fr143],[10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr15,fr1,fr3,fr17,fr140,fr144,fr141,fr142,fr145,fr146],[14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr203,fr242,fr243,fr207,fr244,fr245,fr209,fr246,fr247,fr248],[168,(-44),(-88),9,4,4,84,124,8,164]⟩,⟨[fr190,fr357,fr242,fr358,fr359,fr360,fr361,fr362,fr178,fr363],[2,40,40,80,10,1,40,2,(-42),30]⟩,⟨[fr15,fr3,fr17,fr141,fr501,fr502,fr503,fr504,fr505,fr506],[40,16,16,28,56,(-11),72,28,24,76]⟩,⟨[fr203,fr3,fr190,fr242,fr358,fr359,fr535,fr360,fr536,fr537],[20,42,42,25,50,10,15,1,5,2]⟩,⟨[fr15,fr3,fr17,fr140,fr144,fr141,fr572,fr573,fr574,fr575],[14,2,2,12,6,(-6),1,6,6,16]⟩,⟨[fr15,fr3,fr17,fr140,fr144,fr141,fr142,fr574,fr162,fr135],[56,8,8,8,24,(-4),(-1),4,20,24]⟩]
private theorem frk9:FQ.allOk 9 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr24,fr2,fr583,fr584,fr585,fr586,fr587,fr588,fr589,fr590,fr591],[105,48,2,60,120,(-10),1,100,4,1,55]⟩]
private theorem frk10:FQ.allOk 10 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr3,fr190,fr24,fr249,fr250,fr251,fr252,fr253,fr254,fr246,fr255,fr256],[300,400,120,60,120,600,105,216,100,60,12,12]⟩,⟨[fr3,fr24,fr594,fr595,fr249,fr250,fr596,fr597,fr598,fr599,fr600,fr601],[292,16,292,92,316,80,584,(-139),8,32,8,236]⟩]
private theorem frk11:FQ.allOk 11 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,897150,10389296,751461,599,504560,3673946,3140628,10950498,3140029,13642095,(-7996322),1076448,710586,470530]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr5,fr38,fr63,fr27,fr64,fr65,fr66,fr67],[2,897150,1076448,710586,7969690,27012798,750862,504560,3673946,6742036,19762932,6901856,14089928,3522485,470530]⟩,⟨[fr219,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,863852,10383213,754428,600,504570,3670456,3137349,10950725,3136749,13645724,(-8004992),1054766,723424,470110]⟩,⟨[fr219,fr1,fr22,fr23,fr34,fr2,fr3,fr5,fr38,fr63,fr27,fr64,fr65,fr66,fr67],[4,1727704,2109532,1446848,15937952,54022572,1507656,1009140,7340912,13491924,39528444,13803124,28173748,7043443,940220]⟩,⟨[fr262,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[2,849692,10415273,738796,600,504514,3688856,3154645,10949533,3154045,13626578,(-8003772),1054542,725982,468618]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr3,fr6,fr7,fr27,fr9,fr29,fr30,fr272,fr273],[4,1699384,2109084,1451964,16538976,80701748,1476392,7377712,28205956,10715380,28205956,2811703,937236,1009028,27256756]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr3,fr5,fr38,fr63,fr27,fr64,fr65,fr66,fr67],[1,424846,527271,362991,3986367,13509625,369098,252257,1844428,3362633,9878711,3451556,7051489,1762871,234309]⟩,⟨[fr515,fr1,fr2,fr15,fr222,fr289,fr12,fr5,fr6,fr7,fr9,fr10,fr11,fr13,fr14],[1,131029922,995174995,1086315746,1404,19020833,10000,25027251,168021180,598232712,598231308,777389860,(-345917376),52610867,25376411]⟩,⟨[fr515,fr1,fr23,fr2,fr289,fr12,fr5,fr6,fr7,fr63,fr27,fr64,fr65,fr66,fr67],[1,131029922,52610867,1772566259,19020833,10000,25027251,168021180,34515669,632745573,1375621168,144652711,598229904,181297066,25376411]⟩]
private theorem frk12:FQ.allOk 14 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr0,fr1,fr22,fr23,fr15,fr24,fr3,fr25,fr26,fr27,fr9,fr10,fr28,fr29,fr30,fr31],[18,8074350,9688032,6395274,150763353,42867211,6757758,2704067,11888932,34435115,36386413,166883138,98579074,(-41772284),4234770,1836973]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr3,fr7,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr33,fr31],[54,24223050,29064096,19185822,340909387,20273274,163074846,168202953,244196856,295306055,68115600,429746989,(-136133120),12704310,2704067,5510919]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[6,2691450,3229344,2131758,7108118,40824066,2252586,63636876,11021838,11996184,46433964,27132984,(-28845059),1411590,504560,71205276]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[1,448575,538224,355293,1154735,1587817,9474570,1999364,375431,1261400,3522482,14390346,(-2261090),235265,1685509,126140]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr15,fr3,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[1,448575,538224,355293,1891501,4110617,5904898,375431,3784200,1836973,7044964,7044964,4299146,(-2261090),235265,126140]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr42,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr44,fr45],[2,897150,1076448,710586,8862732,2396,750862,2083296,5458345,3173238,21214688,(-4522180),470530,1784399,3783002,252280]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr50],[1,448575,538224,355293,6831035,1587817,9474570,1999364,375431,1261400,3522482,14390346,(-2261090),235265,1685509,126140]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr35,fr38,fr8,fr10,fr29,fr30,fr39,fr51],[2,897150,1076448,710586,1700904,3812340,7569598,750862,2522800,6307599,1474730,18689492,(-4522180),470530,2633653,252280]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr38,fr10,fr28,fr29,fr30,fr39,fr52,fr53],[11,4934325,5920464,3908223,21250187,15746100,49743804,4129741,38747302,100181321,12702085,(-24871990),2587915,18540599,378420,1009120]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr35,fr38,fr8,fr10,fr29,fr30,fr39,fr54],[6,2691450,3229344,2131758,7625512,11437020,25231594,2252586,5045600,20184197,1901390,56068476,(-13566540),1411590,9162359,126140]⟩,⟨[fr0,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr28,fr29,fr30,fr39,fr55],[3,1345725,1614672,1065879,4763451,7619900,13566492,1126293,1261400,10567446,28984933,1572105,(-6783270),705795,5056527,31535]⟩,⟨[fr0,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr56],[1,448575,538224,355293,2750799,5774119,375431,8829800,1836973,1999364,4186302,4522164,1776346,(-2261090),235265,126140]⟩,⟨[fr0,fr1,fr22,fr23,fr15,fr3,fr25,fr57,fr58,fr27,fr9,fr10,fr32,fr28,fr59,fr60],[24,10765800,12917376,8527032,99440488,9010344,543801,75576504,1836973,162255110,57773154,112219399,543801,167163695,(-43449892),5646360]⟩,⟨[fr0,fr1,fr22,fr23,fr37,fr15,fr16,fr3,fr25,fr57,fr58,fr9,fr10,fr32,fr61,fr62],[24,10765800,12917376,8527032,4908585,433767878,162255110,9010344,543801,75576504,1836973,57773154,279383094,543801,43449892,5646360]⟩,⟨[fr68,fr69,fr70,fr2,fr16,fr3,fr4,fr5,fr6,fr71,fr63,fr72,fr73,fr74,fr75,fr76],[1,538224,355293,20185189,2693802,375437,6,252280,1836973,223036,6821928,448575,9202403,13866460,235265,7044970]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr4,fr5,fr57,fr38,fr72,fr73,fr74,fr29,fr81,fr76],[1,538224,355293,6179066,9038345,2649413,2273982,252280,3371018,1836973,448575,13750355,7687394,137301,235265,9318946]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr5,fr38,fr71,fr72,fr73,fr74,fr82,fr83,fr84,fr85],[4,2152896,1421172,35926354,69041020,8323670,1009120,7347892,13484072,1794300,15451654,26361432,6821946,35001802,3410967,941060]⟩,⟨[fr68,fr1,fr37,fr2,fr24,fr3,fr4,fr5,fr6,fr106,fr74,fr91,fr107,fr108,fr109,fr104],[1,448575,6179066,14834809,5796464,2374811,1999380,252280,1836973,3522482,7687394,274602,5336112,538224,355293,235265]⟩,⟨[fr68,fr1,fr69,fr70,fr37,fr2,fr3,fr4,fr5,fr6,fr74,fr107,fr130,fr131,fr134,fr135],[1,448575,538224,355293,15498012,18357291,2649413,2273982,252280,1836973,7687394,5336112,137301,235265,9318946,7044964]⟩,⟨[fr68,fr1,fr69,fr2,fr3,fr4,fr5,fr6,fr107,fr147,fr14,fr148,fr149,fr135,fr150,fr151],[1,448575,538224,10669897,2649413,2273982,252280,1836973,5336112,137301,355293,235265,23185406,7044964,13866460,7687394]⟩,⟨[fr68,fr1,fr69,fr37,fr2,fr3,fr5,fr6,fr74,fr107,fr147,fr14,fr148,fr135,fr159,fr160],[1,448575,538224,10950048,34275165,375431,252280,1836973,16783322,5336112,(-999690),355293,235265,7044964,13866910,6821946]⟩,⟨[fr68,fr1,fr69,fr37,fr15,fr3,fr4,fr5,fr6,fr74,fr107,fr147,fr14,fr148,fr135,fr161],[2,897150,1076448,21115876,28518040,14617772,13866910,504560,3673946,6617044,10672224,4934075,710586,470530,14089928,27956838]⟩,⟨[fr219,fr1,fr22,fr23,fr15,fr24,fr3,fr25,fr26,fr27,fr9,fr10,fr28,fr29,fr30,fr31],[9,3887334,4746447,3255408,75373692,21430984,3392226,1352951,5941021,17231012,18195865,83431493,49274617,(-20889008),2115495,917614]⟩,⟨[fr219,fr1,fr22,fr23,fr15,fr3,fr7,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr33,fr31],[27,11662002,14239341,9766224,170415385,10176678,81467319,84163860,122055849,147649499,34058475,214822705,(-68078828),6346485,1352951,2752842]⟩,⟨[fr219,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[2,863852,1054766,723424,2366076,13608716,753828,21216074,3670456,3995474,15484998,9041174,(-9618179),470110,168190,23738924]⟩,⟨[fr219,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[2,863852,1054766,723424,2312851,3169418,18956202,3995474,753828,2522850,7043437,28784624,(-4524398),470110,3372981,252285]⟩,⟨[fr219,fr1,fr22,fr23,fr34,fr2,fr15,fr3,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[2,863852,1054766,723424,3783075,8215118,11810050,753828,7568550,3670456,14086874,14086874,8601824,(-4524398),470110,252285]⟩,⟨[fr219,fr1,fr22,fr23,fr15,fr42,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr44,fr45],[2,863852,1054766,723424,8869602,2400,753828,2086281,5459928,3167018,21218474,(-4524398),470110,1789472,3783075,252285]⟩,⟨[fr219,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr50],[2,863852,1054766,723424,13665676,3169418,18956202,3995474,753828,2522850,7043437,28784624,(-4524398),470110,3372981,252285]⟩,⟨[fr219,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr35,fr38,fr8,fr10,fr29,fr30,fr39,fr51],[2,863852,1054766,723424,1697994,3819102,7569750,753828,2522850,6307725,1471424,18693224,(-4524398),470110,2637269,252285]⟩,⟨[fr219,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr38,fr10,fr28,fr29,fr30,fr39,fr52,fr53],[2,863852,1054766,723424,3857468,2863000,9041174,753828,7043437,18215173,2312851,(-4524398),470110,3372981,68805,183480]⟩,⟨[fr219,fr1,fr22,fr23,fr2,fr15,fr24,fr3,fr35,fr38,fr8,fr10,fr29,fr30,fr39,fr54],[4,1727704,2109532,1446848,5077888,7638204,16821400,1507656,3363800,13456400,1260948,37386448,(-9048796),940220,6115488,84095]⟩]
private theorem frk13:FQ.allOk 15 frc13=true:=by decide +kernel
@[reducible] private noncomputable def frc14:List FQ.C:=[⟨[fr219,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr55],[8,3455408,4219064,2893696,4205704,12677672,28731608,36164696,3015312,3363800,28173748,81500496,(-18097592),1880440,13491924,84095]⟩,⟨[fr219,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr56],[2,863852,1054766,723424,5501725,11542168,753828,17659950,3670456,3995474,8372750,9041174,3556124,(-4524398),470110,252285]⟩,⟨[fr219,fr1,fr22,fr23,fr15,fr3,fr25,fr57,fr58,fr27,fr9,fr10,fr32,fr28,fr59,fr60],[6,2591556,3164298,2170272,24877454,2261484,137289,18851058,458807,40545118,14457624,28059563,137289,41784319,(-10867292),1410330]⟩,⟨[fr219,fr1,fr22,fr23,fr37,fr15,fr16,fr3,fr25,fr57,fr58,fr9,fr10,fr32,fr61,fr62],[6,2591556,3164298,2170272,1239201,108446092,40545118,2261484,137289,18851058,458807,14457624,69843882,137289,10867292,1410330]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr16,fr3,fr4,fr5,fr6,fr38,fr63,fr72,fr73,fr75,fr76],[2,1054766,723424,13325238,40814350,33567298,753840,12,504570,3450763,219693,13647488,863852,18417390,470110,14086886]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr16,fr3,fr4,fr5,fr6,fr71,fr72,fr73,fr29,fr81,fr76],[3,1582149,1085136,19987857,5972494,1925660,7954504,6823762,756855,5505684,21130311,1295778,41273573,409559,705165,27954073]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr16,fr3,fr4,fr5,fr38,fr71,fr72,fr83,fr221,fr84,fr85],[3,1582149,1085136,6668357,44937935,12937028,7954504,6823762,756855,5505684,10118943,1295778,14634573,13319500,1705936,705165]⟩,⟨[fr220,fr1,fr2,fr24,fr222,fr3,fr5,fr6,fr106,fr8,fr91,fr107,fr108,fr109,fr104,fr151],[3,1295778,11441823,4392667,3002322,1130742,756855,5505684,571227,19987857,819118,15930351,1582149,1085136,705165,47074547]⟩,⟨[fr220,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr91,fr107,fr108,fr109,fr104,fr223,fr135,fr224],[3,1295778,19987857,32000907,7135386,6004644,756855,5505684,819118,15930351,1582149,1085136,705165,23055971,21130311,27954073]⟩,⟨[fr220,fr1,fr69,fr34,fr2,fr3,fr4,fr5,fr6,fr107,fr147,fr14,fr148,fr149,fr135,fr151],[3,1295778,1582149,19987857,32000907,7954504,6823762,756855,5505684,15930351,409559,1085136,705165,27954073,21130311,23055971]⟩,⟨[fr262,fr1,fr22,fr23,fr15,fr24,fr3,fr25,fr26,fr27,fr9,fr10,fr28,fr29,fr30,fr31],[18,7647228,9490878,6533838,150832716,42889696,6643764,2696198,11918338,34318940,36363754,166970372,98705086,(-41847863),4217562,1844428]⟩,⟨[fr262,fr1,fr22,fr23,fr15,fr3,fr7,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr33,fr31],[54,22941684,28472634,19601514,341249590,19931292,163675686,167665572,244561626,295339604,68109390,430176742,(-136328381),12652686,2696198,5533284]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[12,5098152,6327252,4355892,14300948,81630792,4429176,127176528,22133136,24076188,92687820,54347028,(-57675725),2811708,1009028,142311948]⟩,⟨[fr262,fr1,fr22,fr23,fr37,fr2,fr15,fr24,fr3,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[2,849692,1054542,725982,2294927,3202302,18918810,4012698,738196,2522570,7051489,28763798,(-4523813),468618,3362633,252257]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr15,fr3,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[2,849692,1054542,725982,3782655,8247442,11808786,738196,7567710,3688856,14102978,14102978,8583238,(-4523813),468618,252257]⟩,⟨[fr262,fr1,fr22,fr23,fr15,fr42,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr44,fr45],[2,849692,1054542,725982,8833330,2400,738196,2070481,5451538,3199902,21198488,(-4523813),468618,1762682,3782655,252257]⟩,⟨[fr262,fr1,fr22,fr23,fr3,fr35,fr43,fr38,fr27,fr29,fr30,fr39,fr52,fr263,fr264,fr151],[428,181834088,225671988,155360148,157973944,7779257920,1073222812,1509018646,4374826952,(-2130165879),100284252,719603462,97240724,2917970548,86515452,2807793292]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr52,fr271],[4,1699384,2109084,1451964,3926126,39331600,1476392,40361120,7377712,8025396,30895940,18115676,(-9801147),937236,504514,3014084]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr3,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr52,fr274],[108,45883368,56945268,39203028,126185962,1909536720,39862584,199198224,216685692,834190380,489123252,78438551,25305372,8072224,1513542,1129453332]⟩,⟨[fr262,fr1,fr22,fr23,fr34,fr2,fr3,fr35,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr56],[2,849692,1054542,725982,5501161,11574076,738196,17657990,3688856,4012698,8371774,9057838,3538098,(-4523813),468618,252257]⟩,⟨[fr262,fr1,fr22,fr23,fr15,fr3,fr25,fr57,fr58,fr27,fr9,fr10,fr32,fr28,fr59,fr60],[6,2549076,3163626,2177946,24786466,2214588,130221,19078074,461107,40643090,14382072,28035085,130221,41818679,(-10875241),1405854]⟩,⟨[fr262,fr1,fr22,fr23,fr37,fr15,fr16,fr3,fr25,fr57,fr58,fr9,fr10,fr32,fr61,fr62],[6,2549076,3163626,2177946,1175589,108423824,40643090,2214588,130221,19078074,461107,14382072,69853764,130221,10875241,1405854]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr16,fr3,fr4,fr5,fr6,fr71,fr72,fr73,fr29,fr81,fr76],[3,1581813,1088973,41595084,6012799,1934246,7921483,6814189,756771,5533284,21154467,1274538,41291495,405230,702927,27968656]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr72,fr83,fr221,fr84,fr85],[3,1581813,1088973,28272245,32047209,7921483,6814189,756771,5533284,1934246,23088713,1274538,14645817,13322839,1703551,702927]⟩,⟨[fr275,fr1,fr2,fr3,fr5,fr43,fr38,fr63,fr8,fr277,fr107,fr108,fr109,fr104,fr151,fr278],[1,424846,14133959,369098,252257,10503045,1844428,650,3361983,(-4001836),5306785,527271,362991,234309,16781823,6813539]⟩,⟨[fr275,fr1,fr34,fr15,fr3,fr4,fr5,fr6,fr91,fr107,fr108,fr109,fr104,fr279,fr135,fr46],[1,424846,13865028,10949533,2370341,2001243,252257,1844428,4931596,5306785,527271,362991,234309,13984328,7051489,3301925]⟩,⟨[fr275,fr1,fr34,fr3,fr4,fr5,fr6,fr43,fr91,fr107,fr108,fr109,fr104,fr151,fr135,fr229],[3,1274538,13626428,7111023,6003729,756771,5533284,27968656,810460,15920355,1581813,1088973,702927,23088713,21154467,32047209]⟩,⟨[fr275,fr1,fr34,fr2,fr3,fr5,fr63,fr106,fr277,fr107,fr108,fr109,fr104,fr151,fr163,fr136],[1,424846,13865028,3630914,369098,252257,6814189,7051489,2811703,5306785,527271,362991,234309,16781823,13865678,1844428]⟩,⟨[fr275,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr91,fr107,fr108,fr109,fr104,fr223,fr135,fr282],[3,1274538,13626428,32047209,7111023,6003729,756771,5533284,810460,15920355,1581813,1088973,702927,23088713,21154467,27968656]⟩,⟨[fr275,fr1,fr69,fr34,fr2,fr3,fr4,fr5,fr6,fr107,fr147,fr14,fr148,fr149,fr135,fr151],[3,1274538,1581813,41595084,32047209,7921483,6814189,756771,5533284,15920355,405230,1088973,702927,27968656,21154467,23088713]⟩,⟨[fr288,fr1,fr2,fr15,fr222,fr289,fr12,fr5,fr6,fr7,fr9,fr10,fr11,fr13,fr14,fr42],[1,15000000020,996347313,1086595549,21,16993821,15000000000,25034378,167221836,599313009,599312988,776702845,(-345977482),1170533,52536119,25133492]⟩,⟨[fr288,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr5,fr38,fr63,fr27,fr64,fr65,fr66,fr307],[1,15000000020,1170533,52536119,734247068,1038803111,16993821,15000000000,25034378,167221836,264869295,641768765,511833676,599312967,182109117,25133492]⟩]
private theorem frk14:FQ.allOk 15 frc14=true:=by decide +kernel
@[reducible] private noncomputable def frc15:List FQ.C:=[⟨[fr478,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr65,fr11,fr13,fr14,fr42],[1,30648866,571424319,12239455,10000,25137912,213482628,184979821,545546071,184986841,651174599,7020,(-374006487),51649531,9651048,40337128]⟩,⟨[fr478,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr65,fr11,fr13,fr14,fr73,fr148],[1,30648866,571424319,12239455,25137912,213482628,184979821,545546071,184986841,651174599,7020,(-374006487),51649531,9651048,10000,40337128]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr6,fr7,fr27,fr9,fr29,fr30,fr139,fr272,fr273],[1,30648866,51649531,439924563,1979395025,12239455,10000,213482628,730539932,211243016,730539932,69290273,9651048,40337128,25137912,651174599]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr5,fr38,fr63,fr27,fr65,fr66,fr67,fr309],[1,30648866,51649531,172851195,1479427153,128106096,115866641,10000,25137912,213482628,303574676,1208856316,846406573,222972112,9651048,40337128]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr4,fr5,fr38,fr63,fr27,fr65,fr66,fr67,fr73,fr148],[1,30648866,51649531,172851195,1479427153,128106096,115866641,25137912,213482628,303574676,1208856316,846406573,222972112,9651048,10000,40337128]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr5,fr38,fr63,fr27,fr64,fr65,fr67,fr406,fr479],[1,30648866,51649531,404584477,1363560512,12239455,10000,25137912,213482628,303574676,977123034,347599923,730539932,9651048,182634984,40337128]⟩,⟨[fr515,fr1,fr23,fr15,fr289,fr12,fr25,fr43,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr31],[1,131029922,52610867,279787856,19020833,10000,15692741,221056920,239683468,252442402,600073087,62365291,800978107,(-211211330),25376411,9334510]⟩,⟨[fr515,fr1,fr23,fr15,fr289,fr12,fr7,fr27,fr9,fr10,fr32,fr28,fr29,fr30,fr33,fr31],[3,393089766,157832601,1726308340,57062499,30000,573089952,1095676188,1043872182,1768833779,375408765,2434319803,(-696404954),76129233,15692741,28003530]⟩,⟨[fr515,fr1,fr23,fr34,fr2,fr289,fr12,fr35,fr6,fr7,fr27,fr9,fr29,fr30,fr33,fr36],[1,131029922,52610867,16939887,812933251,19020833,10000,1152807049,168021180,97684884,969011802,347957394,(-489390744),25376411,8342417,1277943304]⟩,⟨[fr515,fr1,fr23,fr37,fr2,fr15,fr24,fr289,fr12,fr35,fr38,fr10,fr29,fr30,fr39,fr40],[2,262059844,105221734,430325547,188387918,2282465056,195369768,38041666,20000,250272510,598229904,3056431628,(-423234006),50752822,262187544,25027251]⟩,⟨[fr515,fr1,fr23,fr34,fr2,fr15,fr289,fr12,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr41],[2,262059844,105221734,375394725,688932938,1171569532,38041666,20000,750817530,336042360,1196459808,1196459808,1054251548,(-423234006),50752822,25027251]⟩,⟨[fr515,fr1,fr23,fr15,fr24,fr289,fr12,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr44,fr45],[2,262059844,105221734,1281375016,14040,38041666,20000,132104065,504035945,188387918,2305614098,(-423234006),50752822,167993585,375408765,25027251]⟩,⟨[fr515,fr1,fr23,fr289,fr12,fr35,fr38,fr27,fr29,fr30,fr39,fr52,fr516,fr151,fr117,fr517],[87,11399603214,4577145429,1654812471,870000,158255040298,26023000824,107377139851,(-32127628606),2207747757,11405158164,2460380353,2743389869,37471473479,79989170472,38575387942]⟩,⟨[fr515,fr1,fr23,fr34,fr2,fr289,fr12,fr35,fr38,fr10,fr29,fr30,fr39,fr52,fr151,fr518],[2,262059844,105221734,2572944573,90703034,38041666,20000,2350137474,598229904,53161508,(-423234006),50752822,262187544,25027251,3223530164,347957394]⟩,⟨[fr515,fr1,fr23,fr34,fr289,fr12,fr35,fr6,fr38,fr8,fr27,fr29,fr30,fr52,fr151,fr404],[2,262059844,105221734,1619775425,38041666,20000,2002180080,112350604,223691756,749076296,257254360,(-423234006),50752822,25027251,3072598820,53161508]⟩,⟨[fr515,fr1,fr23,fr2,fr289,fr12,fr6,fr29,fr30,fr52,fr516,fr223,fr519,fr135,fr403,fr224],[15,1965448830,789163005,18425917203,285312495,150000,2520317700,(-3240706930),380646165,194349571,13290377,24973898850,15547965680,8973448560,19662569665,36182388500]⟩,⟨[fr515,fr1,fr23,fr2,fr15,fr289,fr12,fr35,fr6,fr7,fr9,fr10,fr29,fr30,fr52,fr520],[5,655149610,263054335,4975845959,5431574050,95104165,50000,37440,840105900,2991130800,2991140160,3886963340,(-432408420),126882055,468,125135319]⟩,⟨[fr515,fr1,fr23,fr15,fr289,fr12,fr25,fr57,fr58,fr27,fr9,fr10,fr32,fr28,fr59,fr60],[2,262059844,105221734,790387692,38041666,20000,8049207,683970000,14001765,1366145386,340255494,1036792249,8049207,1438602289,(-329077560),50752822]⟩,⟨[fr515,fr1,fr23,fr37,fr15,fr289,fr12,fr25,fr57,fr58,fr27,fr9,fr10,fr32,fr61,fr62],[2,262059844,105221734,1438602289,3667592270,38041666,20000,8049207,683970000,14001765,1366145386,340255494,2475394538,8049207,329077560,50752822]⟩,⟨[fr523,fr70,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr38,fr63,fr72,fr73,fr74,fr75,fr76],[1,52610867,1446100714,903891783,107937527,126958360,10000,25027251,67167830,100853350,396523204,131029922,1195194147,253201367,25376411,725188264]⟩,⟨[fr523,fr70,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr83,fr221,fr29,fr81],[3,157832601,4141211486,720335785,777398284,30000,75081753,504063540,786562632,393089766,1467520952,1098624002,2233068095,339019901,129256898,76129233]⟩,⟨[fr523,fr70,fr2,fr3,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr82,fr83,fr221,fr84,fr85],[2,105221734,3279073180,350657476,20000,50054502,336042360,524375088,262059844,719214540,1250681524,388699142,1229579302,355579648,130870391,50752822]⟩,⟨[fr523,fr1,fr37,fr2,fr222,fr289,fr13,fr5,fr6,fr63,fr106,fr91,fr225,fr107,fr109,fr104],[9,1179269298,2278812303,7394663181,213265335,171187497,90000,225245259,1512190620,2260245588,1561911774,1152248986,5187671683,3475910727,473497803,228387699]⟩,⟨[fr523,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr138,fr92,fr139,fr344,fr135,fr346],[4,524119688,5258674996,2650310640,2726393972,40000,100109004,672084720,1012805468,1544849212,(-250123201),210443468,101505644,5119313588,2392919616,5069588780]⟩,⟨[fr523,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr107,fr147,fr14,fr148,fr151,fr135,fr159],[3,393089766,3331692097,3042587484,720335785,777398284,30000,75081753,504063540,1158636909,129256898,157832601,76129233,1885186634,1794689712,2572087996]⟩,⟨[fr565,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr65,fr11,fr13,fr14,fr42],[1,37660526,549145352,107160642,100,26282194,39313941,239753569,570225945,239769569,634628222,16000,(-359064969),57411669,28916263,15297580]⟩,⟨[fr565,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr65,fr11,fr13,fr14,fr73,fr148],[1,37660526,549145352,107160642,26282194,39313941,239753569,570225945,239769569,634628222,16000,(-359064969),57411669,28916263,100,15297580]⟩,⟨[fr565,fr1,fr69,fr2,fr3,fr12,fr5,fr38,fr71,fr63,fr27,fr64,fr65,fr66,fr67,fr309],[4,150642104,229646676,7015998076,428642568,400,105128776,157255764,663576888,2261957640,5778494944,276555248,3240046056,738563611,115665052,61190320]⟩,⟨[fr565,fr1,fr69,fr2,fr3,fr5,fr38,fr71,fr63,fr27,fr64,fr65,fr66,fr67,fr73,fr148],[4,150642104,229646676,7015998076,428642568,105128776,157255764,663576888,2261957640,5778494944,276555248,3240046056,738563611,115665052,400,61190320]⟩,⟨[fr565,fr1,fr69,fr2,fr3,fr12,fr5,fr38,fr71,fr63,fr27,fr64,fr65,fr67,fr406,fr479],[4,150642104,229646676,7015998076,428642568,400,105128776,157255764,663576888,2261957640,5778494944,276555248,3240046056,115665052,677373291,61190320]⟩,⟨[fr612,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr65,fr11,fr13,fr14,fr42],[2,67398320,1083886705,168382102,200,52401764,78384654,421709021,1136942267,421741021,1321619878,32000,(-763266448),115402502,17143998,88148366]⟩,⟨[fr612,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr65,fr11,fr13,fr14,fr73,fr148],[2,67398320,1083886705,168382102,52401764,78384654,421709021,1136942267,421741021,1321619878,32000,(-763266448),115402502,17143998,200,88148366]⟩]
private theorem frk15:FQ.allOk 15 frc15=true:=by decide +kernel
@[reducible] private noncomputable def frc16:List FQ.C:=[⟨[fr612,fr1,fr69,fr2,fr3,fr12,fr5,fr38,fr71,fr63,fr27,fr64,fr65,fr66,fr67,fr309],[12,404389920,692415012,21254693100,1010292612,1200,314410584,470307924,1534141672,6877534208,17281818996,1052185060,9352291728,2866963113,102863988,528890196]⟩,⟨[fr612,fr1,fr69,fr2,fr3,fr5,fr38,fr71,fr63,fr27,fr64,fr65,fr66,fr67,fr73,fr148],[12,404389920,692415012,21254693100,1010292612,314410584,470307924,1534141672,6877534208,17281818996,1052185060,9352291728,2866963113,102863988,1200,528890196]⟩,⟨[fr612,fr1,fr69,fr2,fr3,fr12,fr5,fr38,fr71,fr63,fr27,fr64,fr65,fr67,fr406,fr479],[12,404389920,692415012,21254693100,1010292612,1200,314410584,470307924,1534141672,6877534208,17281818996,1052185060,9352291728,102863988,2338072917,528890196]⟩]
private theorem frk16:FQ.allOk 15 frc16=true:=by decide +kernel
@[reducible] private noncomputable def frc17:List FQ.C:=[⟨[fr68,fr69,fr70,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr73,fr79,fr75,fr80],[15,8073360,5329395,207996900,76177941,31741262,48645694,67698033,62066568,3784200,27554595,35224820,6728625,94427973,5451009,3528975,83870514]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr73,fr29,fr81,fr80],[15,8073360,5329395,207996900,76177941,31741262,48645694,67698033,62066568,3784200,27554595,35224820,6728625,94427973,16037934,3528975,83870514]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr86,fr38,fr71,fr78,fr72,fr73,fr74,fr83,fr87,fr88,fr89],[1,538224,355293,201876,23588027,375431,252280,1836973,2614178,252280,448575,1148307,13916864,6035844,9849306,1504250,235265]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr86,fr38,fr71,fr78,fr72,fr73,fr74,fr83,fr87,fr90,fr81],[1,538224,355293,201876,23588027,375431,252280,1836973,2614178,252280,448575,1148307,13916864,6035844,9849306,1504250,235265]⟩,⟨[fr68,fr1,fr37,fr2,fr3,fr4,fr5,fr38,fr71,fr73,fr74,fr91,fr13,fr92,fr96,fr94,fr97],[1,448575,9550084,5667327,2374811,1999380,252280,1836973,3371018,13301780,4316376,274602,538224,355293,4659473,235265,4659473]⟩,⟨[fr68,fr1,fr37,fr2,fr3,fr4,fr5,fr38,fr71,fr73,fr74,fr91,fr101,fr99,fr14,fr100,fr97],[1,448575,9550084,5667327,2374811,1999380,252280,1836973,3371018,13301780,4316376,274602,4659473,538224,355293,235265,4659473]⟩,⟨[fr68,fr1,fr37,fr2,fr3,fr4,fr5,fr38,fr71,fr73,fr74,fr91,fr105,fr99,fr103,fr104,fr97],[1,448575,9550084,5667327,2374811,1999380,252280,1836973,3371018,13301780,4316376,274602,4659473,538224,355293,235265,4659473]⟩,⟨[fr68,fr37,fr2,fr3,fr4,fr5,fr6,fr7,fr106,fr72,fr74,fr91,fr114,fr115,fr112,fr116,fr97],[1,6179066,9038345,2374811,1999380,252280,1836973,5195680,6120322,448575,7687394,274602,538224,355293,1509711,235265,1599312]⟩,⟨[fr68,fr1,fr70,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr74,fr124,fr125,fr59,fr13,fr126],[6,2691450,2131758,247455180,38403267,64969192,62716606,1513680,11021838,14089928,72969718,83198760,94724947,(-52493195),25360163,3229344,1411590]⟩,⟨[fr68,fr1,fr69,fr70,fr2,fr15,fr3,fr5,fr38,fr78,fr73,fr129,fr125,fr130,fr131,fr132,fr133],[3,1345725,1614672,1065879,4801817,694764,24963149,756840,5510919,3371018,14570556,11918428,(-15289446),2960144,705795,53517808,55992236]⟩,⟨[fr68,fr1,fr69,fr70,fr37,fr2,fr3,fr4,fr5,fr57,fr71,fr73,fr125,fr130,fr131,fr136,fr137],[5,2242875,2691120,1776465,69332300,25392647,22566011,20688856,1261400,34063634,1161186,29233116,(-27956838),5345978,1176325,9184865,27956838]⟩,⟨[fr68,fr1,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr125,fr138,fr13,fr92,fr139],[15,6728625,207996900,76177941,31741262,48645694,67698033,62066568,3784200,27554595,35224820,87699348,(-83870514),16037934,8073360,5329395,3528975]⟩,⟨[fr68,fr1,fr69,fr15,fr3,fr4,fr5,fr57,fr73,fr74,fr125,fr147,fr14,fr148,fr136,fr137,fr162],[24,10765800,12917376,933461008,259876768,250866424,6054720,169079136,291878872,332795040,(-209972780),6715705,8527032,5646360,44087352,209972780,378899788]⟩,⟨[fr68,fr1,fr69,fr37,fr2,fr3,fr5,fr71,fr73,fr125,fr147,fr14,fr148,fr163,fr136,fr137,fr164],[1,448575,538224,13866460,17491843,375431,252280,16783322,1708852,(-3522482),1586417,355293,235265,9738358,1836973,3522482,10344428]⟩,⟨[fr68,fr1,fr70,fr37,fr2,fr3,fr86,fr78,fr74,fr165,fr125,fr166,fr107,fr167,fr13,fr89,fr168],[54,24223050,19185822,614438164,252920715,20273274,8112201,108439622,428998886,258981414,704171416,92215220,660567224,(-125316852),29064096,12704310,5510919]⟩,⟨[fr68,fr1,fr70,fr15,fr77,fr3,fr38,fr74,fr125,fr166,fr107,fr167,fr13,fr89,fr39,fr169,fr170],[4,1794300,1421172,143065255,9370295,1501724,14089928,3019027,(-4324695),51794879,12695058,(-9044360),2152896,941060,6742036,504560,52446813]⟩,⟨[fr68,fr1,fr70,fr37,fr2,fr3,fr38,fr74,fr125,fr107,fr167,fr13,fr89,fr39,fr171,fr169,fr172],[1,448575,355293,1605302,28977285,375431,3522482,16783322,6564473,18465058,(-2261090),538224,235265,1685509,5303073,126140,9825237]⟩,⟨[fr68,fr1,fr70,fr2,fr77,fr3,fr38,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr173,fr174,fr151],[3,1345725,1065879,30507077,2999046,1126293,10567446,16651428,43171038,35744700,(-6783270),1614672,705795,5056527,14371336,378420,72289702]⟩,⟨[fr68,fr1,fr70,fr37,fr15,fr3,fr38,fr74,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr179,fr180],[3,1345725,1065879,62538013,2293167,1126293,10567446,52643133,29741674,79442730,55927100,(-10567470),1614672,705795,5056527,13566492,756840]⟩,⟨[fr68,fr1,fr69,fr70,fr37,fr2,fr3,fr86,fr78,fr74,fr165,fr125,fr166,fr107,fr90,fr181,fr168],[54,24223050,29064096,19185822,614438164,252920715,20273274,8112201,108439622,428998886,258981414,704171416,92215220,660567224,125316852,12704310,5510919]⟩,⟨[fr68,fr1,fr69,fr70,fr37,fr2,fr15,fr3,fr38,fr125,fr166,fr107,fr90,fr181,fr39,fr171,fr169],[1,448575,538224,355293,11838466,5643805,9417310,375431,3522482,3289394,6550158,11914900,2261090,235265,1685509,2027994,126140]⟩,⟨[fr68,fr1,fr69,fr70,fr2,fr3,fr38,fr74,fr165,fr166,fr182,fr107,fr90,fr181,fr39,fr173,fr174],[3,1345725,1614672,1065879,37135681,1126293,10567446,16886766,1261400,12193583,6195491,35744700,6783270,705795,5056527,7742732,378420]⟩,⟨[fr68,fr1,fr69,fr70,fr37,fr15,fr3,fr38,fr74,fr165,fr125,fr107,fr90,fr181,fr39,fr179,fr180],[3,1345725,1614672,1065879,62538013,2293167,1126293,10567446,52643133,29741674,79442730,55927100,10567470,705795,5056527,13566492,756840]⟩,⟨[fr68,fr1,fr69,fr70,fr37,fr3,fr6,fr86,fr38,fr78,fr74,fr165,fr125,fr166,fr107,fr81,fr183],[12,5382900,6458688,4263516,182541012,4505172,7686363,3027360,14357313,18608314,17718670,30834802,76923452,41268220,94541040,2823180,18051000]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr15,fr3,fr4,fr5,fr6,fr78,fr129,fr125,fr184,fr185,fr139,fr186],[15,8073360,5329395,256642594,27532247,31741262,116343727,13420874,3784200,27554595,35224820,48645694,(-83870514),(-94427973),(-6728625),3528975,16037934]⟩,⟨[fr68,fr70,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr125,fr184,fr185,fr139,fr187,fr13],[15,5329395,207996900,76177941,31741262,48645694,67698033,62066568,3784200,27554595,35224820,(-83870514),(-94427973),(-6728625),3528975,16037934,8073360]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr78,fr74,fr165,fr125,fr166,fr184,fr185,fr139,fr188,fr168,fr189],[42,22605408,14922306,536784920,579792270,15768102,63310296,388348044,289762844,858957036,63310296,764139250,(-18840150),9881130,147944580,2483559,8112201]⟩,⟨[fr68,fr69,fr70,fr3,fr6,fr38,fr78,fr125,fr166,fr184,fr185,fr139,fr188,fr196,fr169,fr197,fr198],[14,7535136,4974102,5256034,9747031,15970591,22229438,62590856,36394094,193607230,(-6280050),3293710,31655260,67160694,1765960,328451828,378069848]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr38,fr74,fr125,fr184,fr185,fr139,fr188,fr39,fr169,fr199,fr200],[1,538224,355293,22817594,28977285,375431,3522482,16783322,11867546,28622629,(-448575),235265,2261090,1685509,126140,25734456,10606146]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr3,fr38,fr74,fr125,fr184,fr185,fr139,fr188,fr39,fr171,fr199,fr201],[1,538224,355293,1605302,28977285,375431,3522482,16783322,6564473,18016483,(-448575),235265,2261090,1685509,5303073,9825237,126140]⟩,⟨[fr68,fr69,fr70,fr2,fr3,fr38,fr74,fr125,fr184,fr185,fr139,fr188,fr39,fr171,fr196,fr199,fr202],[2,1076448,710586,60362523,750862,7044964,34369295,13128946,36032966,(-897150),470530,4522180,3371018,11408797,4242949,19650474,252280]⟩,⟨[fr68,fr69,fr70,fr2,fr77,fr3,fr38,fr165,fr125,fr184,fr185,fr139,fr39,fr173,fr174,fr151,fr211],[9,4844016,3197637,154831751,8997138,3378879,31702338,22821204,48113874,48930765,(-4037175),2117385,15169581,34069648,1135260,207824746,81399240]⟩]
private theorem frk17:FQ.allOk 16 frc17=true:=by decide +kernel
@[reducible] private noncomputable def frc18:List FQ.C:=[⟨[fr68,fr69,fr70,fr37,fr15,fr3,fr38,fr74,fr165,fr125,fr184,fr185,fr139,fr188,fr39,fr179,fr180],[3,1614672,1065879,62538013,2293167,1126293,10567446,52643133,29741674,79442730,54581375,(-1345725),705795,10567470,5056527,13566492,756840]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr15,fr3,fr4,fr5,fr6,fr78,fr129,fr125,fr212,fr213,fr139,fr214],[15,8073360,5329395,256642594,27532247,31741262,116343727,13420874,3784200,27554595,35224820,48645694,(-83870514),(-92185098),2242875,3528975,16037934]⟩,⟨[fr68,fr37,fr2,fr77,fr3,fr4,fr5,fr6,fr78,fr165,fr166,fr212,fr213,fr139,fr215,fr13,fr92],[72,1078178036,528853836,70299612,142706082,115675050,18164160,132262056,169079136,79792916,144154962,43496800,10765800,16939080,(-14140155),38752128,25581096]⟩,⟨[fr68,fr69,fr70,fr37,fr3,fr6,fr86,fr38,fr78,fr74,fr165,fr125,fr166,fr212,fr213,fr139,fr216],[12,6458688,4263516,182541012,4505172,7686363,3027360,14357313,18608314,17718670,30834802,76923452,41268220,90952440,1794300,2823180,18051000]⟩,⟨[fr68,fr69,fr70,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr125,fr166,fr217,fr218,fr139],[3,1614672,1065879,41599380,23789153,23455382,1175574,7124433,5998140,756840,5510919,7044964,(-8220538),10691956,432740,1345725,705795]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr73,fr79,fr75,fr80],[30,15821490,10851360,199878570,152284632,63507244,97290068,135453186,124145766,7568550,55056840,70434370,12957780,189103146,10894713,7051650,167724438]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr73,fr29,fr81,fr80],[30,15821490,10851360,199878570,152284632,63507244,97290068,135453186,124145766,7568550,55056840,70434370,12957780,189103146,32049663,7051650,167724438]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr6,fr86,fr7,fr71,fr78,fr72,fr83,fr221,fr87,fr88,fr89],[1,527383,361712,5254228,9669896,376914,1835228,252285,10244806,16531388,252285,431926,4878191,1156106,9851182,1505344,235055]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr6,fr86,fr7,fr71,fr78,fr72,fr83,fr221,fr87,fr90,fr81],[1,527383,361712,5254228,9669896,376914,1835228,252285,10244806,16531388,252285,431926,4878191,1156106,9851182,1505344,235055]⟩,⟨[fr220,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr73,fr91,fr13,fr92,fr96,fr94,fr97],[6,2591556,39975714,8093668,14270772,12009288,1513710,11011368,3851320,46111942,79955590,1638236,3164298,2170272,27954073,1410330,27954073]⟩,⟨[fr220,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr73,fr91,fr101,fr99,fr14,fr100,fr97],[6,2591556,39975714,8093668,14270772,12009288,1513710,11011368,3851320,46111942,79955590,1638236,27954073,3164298,2170272,1410330,27954073]⟩,⟨[fr220,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr73,fr91,fr105,fr99,fr103,fr104,fr97],[6,2591556,39975714,8093668,14270772,12009288,1513710,11011368,3851320,46111942,79955590,1638236,27954073,3164298,2170272,1410330,27954073]⟩,⟨[fr220,fr34,fr2,fr3,fr4,fr5,fr38,fr71,fr8,fr72,fr91,fr225,fr114,fr115,fr112,fr116,fr97],[3,12041191,14488681,7135386,6004644,756855,5505684,2172277,7946666,1295778,819118,10441847,1582149,1085136,4496547,705165,4782780]⟩,⟨[fr220,fr1,fr70,fr34,fr15,fr3,fr5,fr6,fr38,fr78,fr73,fr129,fr124,fr125,fr59,fr13,fr126],[16,6910816,5787392,36638980,32678962,145956472,4036560,5065203,24298445,21366034,97696044,69962924,9379622,(-91328958),18969078,8438128,3760880]⟩,⟨[fr220,fr1,fr69,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr73,fr129,fr125,fr130,fr131],[10,4319260,5273830,3617120,25244268,9379622,12217182,86532984,2522850,4924431,13427849,14526224,58715122,41381922,(-55908146),10683221,2350550]⟩,⟨[fr220,fr1,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr73,fr129,fr125,fr138,fr13,fr92,fr139],[10,4319260,25244268,9379622,12217182,86532984,2522850,4924431,13427849,14526224,58715122,41381922,(-55908146),10683221,5273830,3617120,2350550]⟩,⟨[fr220,fr1,fr69,fr2,fr3,fr6,fr86,fr74,fr125,fr107,fr147,fr14,fr148,fr135,fr223,fr226,fr159],[1,431926,527383,28996223,376914,1835228,252285,19326327,9851182,25012481,(-1505344),361712,235055,7043437,(-2542654),9598897,25736661]⟩,⟨[fr220,fr1,fr69,fr34,fr2,fr3,fr4,fr5,fr57,fr71,fr73,fr125,fr147,fr14,fr148,fr136,fr137],[10,4319260,5273830,66626190,50761544,45151062,41381922,2522850,68125328,2309042,58715122,(-55908146),10683221,3617120,2350550,18352280,55908146]⟩,⟨[fr220,fr1,fr70,fr34,fr16,fr3,fr86,fr71,fr78,fr165,fr125,fr166,fr107,fr167,fr13,fr89,fr168],[81,34986006,29298672,139947065,222097210,30530034,12176559,126471264,120487291,346255885,971749553,222605437,988595043,(-188001072),42718023,19039455,8258526]⟩,⟨[fr220,fr1,fr70,fr15,fr16,fr3,fr38,fr125,fr107,fr167,fr13,fr89,fr39,fr171,fr196,fr169,fr227],[30,12957780,10851360,2849721636,2938827286,11307420,105651555,1670654130,3500611770,(-657342300),15821490,7051650,50594715,628930510,414404540,62731908,117895266]⟩,⟨[fr220,fr1,fr70,fr77,fr3,fr38,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr196,fr169,fr151,fr46],[2,863852,723424,6102704,753828,7043437,6996770,20574690,23782534,(-4524398),1054766,470110,3372981,3164234,252285,30403112,2933286]⟩,⟨[fr220,fr1,fr70,fr34,fr77,fr3,fr38,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr228,fr151,fr229],[2,863852,723424,6428251,7043437,753828,7043437,6896987,13647524,10327334,(-2001548),1054766,470110,3372981,504570,33567346,14290501]⟩,⟨[fr220,fr1,fr70,fr34,fr2,fr3,fr6,fr125,fr166,fr107,fr167,fr13,fr89,fr169,fr223,fr226,fr135],[2,863852,723424,13325238,7227718,753828,3670456,6581150,17157774,23782534,(-4524398),1054766,470110,252285,(-35063750),4058300,14086874]⟩,⟨[fr220,fr1,fr70,fr34,fr2,fr3,fr38,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr174,fr151,fr233],[6,2591556,2170272,38942440,9508254,2261484,21130311,31307474,86353872,79338550,(-13573194),3164298,1410330,10118943,756855,115839138,11986422]⟩,⟨[fr220,fr1,fr70,fr37,fr15,fr3,fr38,fr74,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr179,fr180],[2,863852,723424,630080,1528384,753828,7043437,35095730,19827074,52962898,37237734,(-7047248),1054766,470110,3372981,9041174,504570]⟩,⟨[fr220,fr1,fr69,fr70,fr34,fr16,fr3,fr86,fr71,fr78,fr165,fr125,fr166,fr107,fr90,fr181,fr168],[81,34986006,42718023,29298672,139947065,222097210,30530034,12176559,126471264,120487291,346255885,971749553,222605437,988595043,188001072,19039455,8258526]⟩,⟨[fr220,fr1,fr69,fr70,fr15,fr77,fr3,fr38,fr165,fr125,fr166,fr107,fr90,fr181,fr39,fr196,fr169],[2,863852,1054766,723424,7729606,3169418,753828,7043437,1130198,8841546,8799858,23782534,4524398,470110,3372981,6097520,252285]⟩,⟨[fr220,fr1,fr69,fr70,fr34,fr2,fr3,fr38,fr71,fr125,fr166,fr182,fr107,fr90,fr181,fr39,fr174],[2,863852,1054766,723424,14312638,3169418,753828,4831862,4423150,(-2522850),8547474,4552000,23782534,4524398,470110,1161406,252285]⟩,⟨[fr220,fr1,fr69,fr70,fr37,fr15,fr3,fr38,fr74,fr165,fr125,fr107,fr90,fr181,fr39,fr179,fr180],[2,863852,1054766,723424,630080,1528384,753828,7043437,35095730,19827074,52962898,37237734,7047248,470110,3372981,9041174,504570]⟩,⟨[fr220,fr1,fr69,fr70,fr34,fr16,fr3,fr6,fr86,fr38,fr78,fr165,fr125,fr166,fr107,fr81,fr183],[6,2591556,3164298,2170272,23041148,8874802,2261484,3832251,1513710,7179117,9300796,15420856,38475482,20631610,47128242,1410330,9032064]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr184,fr185,fr139,fr186],[10,5273830,3617120,25244268,9379622,12217182,86532984,2522850,4924431,13427849,14526224,41381922,(-55908146),(-63034382),(-4319260),2350550,10683221]⟩,⟨[fr220,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr184,fr185,fr139,fr187,fr13],[10,3617120,25244268,9379622,12217182,86532984,2522850,4924431,13427849,14526224,41381922,(-55908146),(-63034382),(-4319260),2350550,10683221,5273830]⟩]
private theorem frk18:FQ.allOk 16 frc18=true:=by decide +kernel
@[reducible] private noncomputable def frc19:List FQ.C:=[⟨[fr220,fr69,fr70,fr34,fr16,fr3,fr86,fr71,fr78,fr165,fr125,fr166,fr184,fr185,fr139,fr188,fr168],[81,42718023,29298672,139947065,222097210,30530034,12176559,126471264,120487291,346255885,971749553,222605437,953609037,(-34986006),19039455,188001072,8258526]⟩,⟨[fr220,fr69,fr70,fr3,fr38,fr125,fr184,fr185,fr139,fr188,fr39,fr171,fr196,fr169,fr151,fr241,fr198],[4,2109532,1446848,1507656,14086874,51551700,122616164,(-1727704),940220,21693759,6745962,22120508,24385492,504570,42749200,50579852,64588348]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr77,fr3,fr38,fr125,fr184,fr185,fr139,fr39,fr196,fr169,fr151,fr211],[6,3164298,2170272,9419438,42600200,21200830,2261484,21130311,1645858,32560862,(-2591556),1410330,10118943,15278138,756855,85423900,54292776]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr6,fr125,fr166,fr184,fr185,fr139,fr188,fr169,fr223,fr226,fr135],[2,1054766,723424,13325238,7227718,753828,3670456,6581150,17157774,22918682,(-863852),470110,4524398,252285,(-35063750),4058300,14086874]⟩,⟨[fr220,fr69,fr70,fr3,fr38,fr125,fr184,fr185,fr139,fr188,fr39,fr173,fr151,fr258,fr259,fr196,fr201],[2,1054766,723424,753828,7043437,18771602,47299586,(-863852),470110,4524398,3372981,11060254,21374600,18285678,7004248,23253000,252285]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr38,fr165,fr125,fr184,fr185,fr139,fr39,fr151,fr211,fr259,fr202],[6,3164298,2170272,55042295,57807819,2261484,21130311,15207619,32061096,32560862,(-2591556),1410330,10118943,115839138,54292776,5993211,756855]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr38,fr125,fr184,fr185,fr139,fr39,fr174,fr151,fr211,fr198,fr260],[2,1054766,723424,23416638,34476892,753828,7043437,(-2522850),4710682,(-863852),470110,3372981,252285,38613046,18097592,17205356,13209882]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr38,fr165,fr125,fr184,fr185,fr139,fr39,fr151,fr211,fr261,fr258],[6,3164298,2170272,20247508,45759768,2261484,21130311,19728206,59184618,68725558,(-2591556),1410330,10118943,100702038,24018576,1513710,42260622]⟩,⟨[fr220,fr69,fr70,fr37,fr15,fr3,fr38,fr74,fr165,fr125,fr184,fr185,fr139,fr188,fr39,fr179,fr180],[2,1054766,723424,630080,1528384,753828,7043437,35095730,19827074,52962898,36373882,(-863852),470110,7047248,3372981,9041174,504570]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr212,fr213,fr139,fr214],[30,15821490,10851360,75732804,28138866,36651546,259598952,7568550,14773293,40283547,43578672,124145766,(-167724438),(-184783886),4319260,7051650,32049663]⟩,⟨[fr220,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr212,fr213,fr139,fr215,fr13,fr92],[30,75732804,28138866,36651546,259598952,7568550,14773293,40283547,43578672,124145766,(-167724438),(-184783886),4319260,7051650,32049663,15821490,10851360]⟩,⟨[fr220,fr69,fr70,fr34,fr16,fr3,fr6,fr86,fr38,fr78,fr165,fr125,fr166,fr212,fr213,fr139,fr216],[6,3164298,2170272,23041148,8874802,2261484,3832251,1513710,7179117,9300796,15420856,38475482,20631610,45400538,863852,1410330,9032064]⟩,⟨[fr220,fr69,fr70,fr34,fr2,fr3,fr5,fr6,fr38,fr78,fr165,fr129,fr125,fr166,fr217,fr218,fr139],[21,11075043,7595952,79260827,105771108,91980210,5297985,15839037,22700751,34170225,18621664,42032508,(-20337741),37539219,3649681,9070446,4936155]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr16,fr276,fr3,fr5,fr6,fr86,fr71,fr78,fr72,fr73,fr75,fr76],[4,2109084,1451964,55460107,53444807,38921346,27256816,1476392,1009023,7377712,5,28205941,5,1699384,36884116,937236,28205936]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr73,fr79,fr75,fr80],[15,7909065,5444865,207975420,76330077,31688504,48648523,67576071,62039601,3783855,27666420,35257445,6372690,94582851,5466573,3514635,83905968]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr73,fr29,fr81,fr80],[15,7909065,5444865,207975420,76330077,31688504,48648523,67576071,62039601,3783855,27666420,35257445,6372690,94582851,16010478,3514635,83905968]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr16,fr3,fr6,fr86,fr71,fr78,fr72,fr83,fr221,fr87,fr88,fr89],[2,1054542,725982,24904498,39822946,20469696,738196,3688856,504514,12589436,504514,849692,9763878,2321044,19682546,3010271,468618]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr16,fr3,fr6,fr86,fr71,fr78,fr72,fr83,fr221,fr87,fr90,fr81],[2,1054542,725982,24904498,39822946,20469696,738196,3688856,504514,12589436,504514,849692,9763878,2321044,19682546,3010271,468618]⟩,⟨[fr275,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr73,fr91,fr13,fr92,fr96,fr94,fr97],[3,1274538,41595084,4078553,7111023,6003729,756771,5533284,1934246,23088713,40016957,810460,1581813,1088973,13984328,702927,13984328]⟩,⟨[fr275,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr73,fr91,fr101,fr99,fr14,fr100,fr97],[3,1274538,41595084,4078553,7111023,6003729,756771,5533284,1934246,23088713,40016957,810460,13984328,1581813,1088973,702927,13984328]⟩,⟨[fr275,fr1,fr34,fr2,fr3,fr4,fr5,fr6,fr7,fr71,fr73,fr91,fr105,fr99,fr103,fr104,fr97],[3,1274538,41595084,4078553,7111023,6003729,756771,5533284,1934246,23088713,40016957,810460,13984328,1581813,1088973,702927,13984328]⟩,⟨[fr275,fr34,fr2,fr3,fr4,fr5,fr38,fr71,fr8,fr72,fr91,fr225,fr114,fr115,fr112,fr116,fr97],[3,33655674,14548665,7111023,6003729,756771,5533284,2148489,7939410,1274538,810460,10470112,1581813,1088973,4472451,702927,4779567]⟩,⟨[fr275,fr1,fr70,fr34,fr15,fr3,fr5,fr6,fr38,fr78,fr73,fr129,fr124,fr125,fr59,fr13,fr126],[4,1699384,1451964,37963520,8213758,36469576,1009028,1306757,6070955,5354682,24475408,17496592,2381746,(-22851274),4745810,2109084,937236]⟩,⟨[fr275,fr1,fr69,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr73,fr129,fr125,fr130,fr131],[5,2124230,2636355,1814955,48645273,4763492,6099142,43205224,1261285,2526601,6695539,7288789,29403387,20679867,(-27968656),5336826,1171545]⟩,⟨[fr275,fr1,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr73,fr129,fr125,fr138,fr13,fr92,fr139],[5,2124230,48645273,4763492,6099142,43205224,1261285,2526601,6695539,7288789,29403387,20679867,(-27968656),5336826,2636355,1814955,1171545]⟩,⟨[fr275,fr1,fr69,fr2,fr3,fr6,fr86,fr74,fr125,fr107,fr147,fr14,fr148,fr135,fr223,fr226,fr159],[2,849692,1054542,43577722,738196,3688856,504514,24224472,19682546,49978662,(-3010271),725982,468618,14102978,9339174,19178032,51450014]⟩,⟨[fr275,fr1,fr69,fr34,fr2,fr3,fr4,fr5,fr57,fr71,fr73,fr125,fr147,fr14,fr148,fr136,fr137],[5,2124230,2636355,69325140,25443359,22525357,20679867,1261285,34067798,1189647,29403387,(-27968656),5336826,1814955,1171545,9222140,27968656]⟩,⟨[fr275,fr1,fr70,fr34,fr16,fr3,fr86,fr71,fr78,fr165,fr125,fr166,fr107,fr167,fr13,fr89,fr168],[162,68825052,58804542,1445697698,442776232,59793876,24265782,252830256,241170814,693171796,1945609616,445469506,1978231218,(-376630767),85417902,37958058,16599852]⟩,⟨[fr275,fr1,fr70,fr34,fr15,fr77,fr3,fr38,fr125,fr166,fr107,fr167,fr13,fr89,fr39,fr196,fr169],[6,2549076,2177946,39699856,39873650,9606906,2214588,21154467,19705960,29704858,71252630,(-13571439),3163626,1405854,10087899,21745156,756771]⟩,⟨[fr275,fr1,fr70,fr34,fr2,fr3,fr38,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr174,fr151,fr233],[6,2549076,2177946,82174640,9606906,2214588,21154467,31286368,86291394,79278026,(-13571439),3163626,1405854,10087899,756771,115826358,12038094]⟩,⟨[fr275,fr1,fr70,fr34,fr15,fr3,fr38,fr74,fr165,fr125,fr107,fr167,fr13,fr89,fr39,fr179,fr180],[6,2549076,2177946,41264452,4590864,2214588,21154467,105281802,59492324,158871168,111613750,(-21139149),3163626,1405854,10087899,27173514,1513542]⟩,⟨[fr275,fr1,fr69,fr70,fr34,fr16,fr3,fr86,fr71,fr78,fr165,fr125,fr166,fr107,fr90,fr181,fr168],[162,68825052,85417902,58804542,1445697698,442776232,59793876,24265782,252830256,241170814,693171796,1945609616,445469506,1978231218,376630767,37958058,16599852]⟩]
private theorem frk19:FQ.allOk 16 frc19=true:=by decide +kernel
@[reducible] private noncomputable def frc20:List FQ.C:=[⟨[fr275,fr1,fr69,fr70,fr34,fr15,fr77,fr3,fr38,fr125,fr166,fr107,fr90,fr181,fr39,fr196,fr169],[6,2549076,3163626,2177946,39699856,39873650,9606906,2214588,21154467,19705960,29704858,71252630,13571439,1405854,10087899,21745156,756771]⟩,⟨[fr275,fr1,fr69,fr70,fr34,fr2,fr3,fr38,fr71,fr125,fr166,fr182,fr107,fr90,fr181,fr39,fr174],[6,2549076,3163626,2177946,86187338,9606906,2214588,14591146,13126642,(-7567710),25674929,13636835,71252630,13571439,1405854,3524578,756771]⟩,⟨[fr275,fr1,fr69,fr70,fr34,fr15,fr3,fr38,fr74,fr165,fr125,fr107,fr90,fr181,fr39,fr179,fr180],[6,2549076,3163626,2177946,41264452,4590864,2214588,21154467,105281802,59492324,158871168,111613750,21139149,1405854,10087899,27173514,1513542]⟩,⟨[fr275,fr1,fr69,fr70,fr34,fr16,fr3,fr6,fr86,fr38,fr78,fr165,fr125,fr166,fr107,fr81,fr183],[6,2549076,3163626,2177946,66274076,8792814,2214588,3889803,1513542,7176765,9318468,15402550,38402724,20644914,47035958,1405854,9030813]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr184,fr185,fr139,fr186],[5,2636355,1814955,48645273,4763492,6099142,43205224,1261285,2526601,6695539,7288789,20679867,(-27968656),(-31527617),(-2124230),1171545,5336826]⟩,⟨[fr275,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr184,fr185,fr139,fr187,fr13],[5,1814955,48645273,4763492,6099142,43205224,1261285,2526601,6695539,7288789,20679867,(-27968656),(-31527617),(-2124230),1171545,5336826,2636355]⟩,⟨[fr275,fr69,fr70,fr34,fr16,fr3,fr86,fr71,fr78,fr165,fr125,fr166,fr184,fr185,fr139,fr188,fr168],[162,85417902,58804542,1445697698,442776232,59793876,24265782,252830256,241170814,693171796,1945609616,445469506,1909406166,(-68825052),37958058,376630767,16599852]⟩,⟨[fr275,fr69,fr70,fr15,fr3,fr38,fr125,fr166,fr184,fr185,fr139,fr188,fr39,fr169,fr283,fr241,fr284],[4,2109084,1451964,128059828,1476392,14102978,48115748,48796780,115759252,(-1699384),937236,21416429,6725266,504514,55460112,49475212,43070608]⟩,⟨[fr275,fr69,fr70,fr34,fr3,fr38,fr125,fr184,fr185,fr139,fr188,fr39,fr171,fr196,fr169,fr151,fr285],[6,3163626,2177946,24847427,2214588,21154467,19705960,68703554,(-2549076),1405854,13571439,10087899,14852429,36597585,756771,64093353,39311764]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr77,fr3,fr38,fr125,fr184,fr185,fr139,fr39,fr196,fr169,fr151,fr211],[6,3163626,2177946,52671148,42676150,21216512,2214588,21154467,1610708,32513050,(-2549076),1405854,10087899,15259510,756771,85431428,54285756]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr3,fr6,fr125,fr166,fr184,fr185,fr139,fr188,fr169,fr223,fr226,fr135],[6,3163626,2177946,83190168,21745156,2214588,11066568,19705960,51450014,68703554,(-2549076),1405854,13571439,756771,(-105109118),12138250,42308934]⟩,⟨[fr275,fr69,fr70,fr34,fr3,fr38,fr125,fr184,fr185,fr139,fr188,fr39,fr151,fr211,fr259,fr196,fr201],[16,8436336,5807856,26653328,5905568,56411912,32745988,143603000,(-6797536),3748944,21338075,26901064,170915608,59409716,85028132,97593560,2018056]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr3,fr38,fr165,fr125,fr184,fr185,fr139,fr39,fr151,fr211,fr259,fr202],[6,3163626,2177946,98263543,57873615,2214588,21154467,15197465,32005638,32513050,(-2549076),1405854,10087899,115826358,54285756,6019047,756771]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr3,fr38,fr125,fr184,fr185,fr139,fr39,fr174,fr151,fr211,fr198,fr260],[2,1054542,725982,37820336,34488670,738196,7051489,(-2522570),4718738,(-849692),468618,3362633,252257,38608786,18095252,17203814,13191116]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr3,fr38,fr165,fr125,fr184,fr185,fr139,fr39,fr151,fr211,fr261,fr258],[6,3163626,2177946,63463784,45800400,2214588,21154467,19726384,59179152,68744402,(-2549076),1405854,10087899,100690938,24014916,1513542,42308934]⟩,⟨[fr275,fr69,fr70,fr34,fr15,fr3,fr38,fr74,fr165,fr125,fr184,fr185,fr139,fr188,fr39,fr179,fr180],[6,3163626,2177946,41264452,4590864,2214588,21154467,105281802,59492324,158871168,109064674,(-2549076),1405854,21139149,10087899,27173514,1513542]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr15,fr3,fr5,fr6,fr38,fr78,fr129,fr125,fr212,fr213,fr139,fr214],[15,7909065,5444865,145935819,14290476,18297426,129615672,3783855,7579803,20086617,21866367,62039601,(-83905968),(-92458621),2124230,3514635,16010478]⟩,⟨[fr275,fr69,fr70,fr34,fr16,fr3,fr6,fr86,fr38,fr78,fr165,fr125,fr166,fr212,fr213,fr139,fr216],[6,3163626,2177946,66274076,8792814,2214588,3889803,1513542,7176765,9318468,15402550,38402724,20644914,45336574,849692,1405854,9030813]⟩,⟨[fr275,fr69,fr70,fr34,fr2,fr3,fr5,fr6,fr38,fr78,fr165,fr129,fr125,fr166,fr217,fr218,fr139],[1,527271,362991,10977947,5047898,4371584,252257,766712,1077716,1632019,885838,2001243,(-975748),1786208,188063,424846,234309]⟩,⟨[fr288,fr1,fr69,fr70,fr15,fr77,fr289,fr12,fr86,fr7,fr27,fr9,fr10,fr28,fr29,fr89,fr168],[2,30000000040,2341066,105072238,1448286604,124389572,33987642,30000000000,31488552,389311398,476125350,701067646,1450449098,1595631708,(-421767927),50266984,18580204]⟩,⟨[fr288,fr1,fr69,fr70,fr15,fr289,fr12,fr7,fr27,fr9,fr10,fr290,fr28,fr29,fr89,fr291,fr168],[2,30000000040,2341066,105072238,1154393452,33987642,30000000000,383052854,728033766,697938374,1180677586,250343780,1616624076,(-463752663),50266984,10496184,18580204]⟩,⟨[fr288,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr292,fr6,fr7,fr27,fr9,fr29,fr89,fr291,fr293],[12,180000000240,14046396,630433428,213899276,9747164016,203925852,180000000000,13826623692,2006662032,1183504884,11609972916,4187630244,(-5871479411),301601904,100137512,15328686372]⟩,⟨[fr288,fr1,fr69,fr70,fr2,fr15,fr289,fr12,fr292,fr38,fr9,fr10,fr28,fr29,fr89,fr39,fr294],[2,30000000040,2341066,105072238,190219410,1422159758,33987642,30000000000,250343780,402062153,197250814,2429608962,625859660,(-423332563),50266984,67618481,25034378]⟩,⟨[fr288,fr1,fr69,fr70,fr2,fr15,fr24,fr289,fr12,fr43,fr38,fr10,fr29,fr89,fr39,fr298,fr299],[2,30000000040,2341066,105072238,190219410,1278002330,210,33987642,30000000000,322422494,599312967,2304437282,(-423332563),50266984,264869295,375515670,25034378]⟩,⟨[fr288,fr1,fr69,fr70,fr2,fr15,fr289,fr12,fr292,fr6,fr7,fr9,fr10,fr28,fr29,fr89,fr301],[2,30000000040,2341066,105072238,190219410,671128418,33987642,30000000000,250343780,334443672,197250814,697938374,1303061952,751031550,(-423332563),50266984,25034378]⟩,⟨[fr288,fr1,fr69,fr70,fr2,fr15,fr289,fr12,fr6,fr7,fr9,fr10,fr28,fr29,fr89,fr302,fr303],[22,330000000440,25751726,1155794618,2843444850,3126568338,373864062,330000000000,3678880392,2169758954,7677322114,12205759342,12392019420,(-4656658193),552936824,75103134,200275024]⟩,⟨[fr288,fr1,fr69,fr70,fr37,fr2,fr15,fr24,fr289,fr12,fr292,fr38,fr10,fr29,fr89,fr39,fr304],[6,90000000120,7023198,315216714,409623308,570658230,2331944310,2093815122,101962926,90000000000,500687560,1797938901,6162280506,(-1269997689),150800952,794607885,12517189]⟩,⟨[fr288,fr1,fr69,fr70,fr37,fr2,fr15,fr289,fr12,fr292,fr6,fr7,fr9,fr10,fr29,fr89,fr305],[12,180000000240,14046396,630433428,6008251980,1141316460,15041899348,203925852,180000000000,500687560,2006662032,1183504884,4187630244,13325936132,(-2539995378),301601904,12517189]⟩,⟨[fr288,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr29,fr89,fr306],[2,30000000040,2341066,105072238,545956738,1021153252,33987642,30000000000,1752406460,334443672,197250814,830933842,697938374,552030822,(-423332563),50266984,25034378]⟩,⟨[fr288,fr1,fr69,fr70,fr15,fr289,fr12,fr86,fr57,fr58,fr27,fr9,fr10,fr290,fr28,fr59,fr181],[2,30000000040,2341066,105072238,797979464,33987642,30000000000,8263297,673867450,13935153,1358685040,345990160,1039093169,8263297,1433054923,(-328866907),50266984]⟩,⟨[fr288,fr1,fr69,fr70,fr37,fr15,fr16,fr289,fr12,fr86,fr57,fr58,fr9,fr10,fr290,fr61,fr81],[2,30000000040,2341066,105072238,74369883,3664089310,1358685040,33987642,30000000000,8263297,673867450,13935153,345990160,2472148092,8263297,328866907,50266984]⟩,⟨[fr308,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr63,fr72,fr73,fr74,fr310,fr76],[2,2341066,105072238,454147540,2867693558,224259360,258247002,30000000000,50068756,124463173,209980499,778664936,30000000040,32136762088,2297884226,50266984,1456872936]⟩]
private theorem frk20:FQ.allOk 16 frc20=true:=by decide +kernel
@[reducible] private noncomputable def frc21:List FQ.C:=[⟨[fr308,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr83,fr29,fr314],[3,3511599,157608357,3033159067,4134911984,725721508,776702971,45000000000,75103134,501665508,794607885,45000000060,46409166196,1094888582,2574641872,128868311,75400476]⟩,⟨[fr308,fr92,fr309,fr37,fr2,fr3,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr82,fr83,fr84,fr315],[8,9364264,420288952,7570622198,13097639880,1417455374,120000000000,200275024,1337774688,2118954360,120000000160,123239974542,4990910808,1553405942,6347909678,518455969,201067936]⟩,⟨[fr308,fr1,fr37,fr2,fr222,fr289,fr13,fr5,fr6,fr63,fr106,fr91,fr225,fr107,fr329,fr330,fr328],[6,90000000120,8256095298,4935467223,141305226,101962926,90000000000,150206268,1003331016,1510644492,1042616655,767247326,3461813699,2330951472,7023198,315216714,150800952]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr130,fr340,fr134,fr135],[3,45000000060,3511599,157608357,4813193054,4929519869,725721508,776702971,45000000000,75103134,501665508,1889496467,1165475736,128868311,75400476,2574641872,1797938901]⟩,⟨[fr308,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr138,fr14,fr318,fr342,fr344,fr135,fr346],[12,180000000240,47183917000,12460314100,12664239952,180000000000,300412536,2006662032,16512190596,4661902944,(-1873883773),14046396,630433428,301601904,19855995556,7191755604,28672284204]⟩,⟨[fr308,fr1,fr92,fr2,fr15,fr289,fr13,fr5,fr6,fr74,fr107,fr147,fr42,fr349,fr135,fr159,fr160],[2,30000000040,2341066,9050164210,2173191408,33987642,30000000000,50068756,334443672,5504063642,776983824,(-172988783),105072238,50266984,1198625934,2752031876,1553405942]⟩,⟨[fr308,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr147,fr42,fr349,fr135,fr159,fr162],[8,120000000160,9364264,77786600964,14925541252,15061491820,120000000000,200275024,1337774688,30864122620,3107935296,(-2903922145),420288952,201067936,4794503736,19855995556,38970851692]⟩,⟨[fr308,fr1,fr92,fr2,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr147,fr42,fr349,fr135,fr161,fr164],[2,30000000040,2341066,5897989625,110722475,144710117,30000000000,50068756,334443672,2752031766,776983824,515019186,105072238,50266984,1198625934,1343336051,2462611642]⟩,⟨[fr368,fr1,fr2,fr289,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr64,fr11,fr13,fr14,fr42,fr77],[1,396340163,720026065,117489708,3471623153,24678674,366179461,328536216,535642148,328536216,492271024,7020,(-484694510),47180442,4876016,9664837,34221813]⟩,⟨[fr368,fr1,fr2,fr289,fr5,fr6,fr7,fr8,fr9,fr10,fr64,fr11,fr13,fr14,fr42,fr73,fr340],[1,396340163,720026065,117489708,24678674,366179461,328536216,535642148,328536216,492271024,7020,(-484694510),47180442,4876016,9664837,3471623153,34221813]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr6,fr7,fr9,fr29,fr89,fr317,fr383,fr272,fr273],[2,792680326,94360884,9752032,1071270256,3495892514,234979416,6943246306,732358922,1554900312,1641628520,25470309,19329674,68443626,86728208,49357348,1071284296]⟩,⟨[fr368,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr5,fr307,fr395,fr92,fr317,fr396,fr151,fr135,fr136],[6,2378040978,283082652,1969070056,8238947526,279617840,984556088,20829738918,148072044,57989022,(-408741317),29256096,205330878,6169626272,5911546768,5185070184,2197076766]⟩,⟨[fr368,fr1,fr69,fr2,fr276,fr289,fr12,fr5,fr6,fr307,fr395,fr92,fr317,fr396,fr151,fr135,fr397],[2,792680326,94360884,2511336426,984556088,234979416,6943246306,49357348,732358922,19329674,(-54200765),9752032,68443626,2712898776,3283257040,1728356728,984542048]⟩,⟨[fr368,fr1,fr69,fr37,fr2,fr289,fr12,fr5,fr6,fr307,fr395,fr92,fr317,fr396,fr151,fr135,fr278],[2,792680326,94360884,14040,3495892514,234979416,6943246306,49357348,732358922,19329674,(-300339787),9752032,68443626,2712912816,3283257040,1728356728,984556088]⟩,⟨[fr368,fr1,fr69,fr34,fr15,fr3,fr4,fr12,fr5,fr6,fr27,fr66,fr307,fr92,fr317,fr135,fr279],[2,792680326,94360884,2374401482,2481065886,1121476992,1356456408,6943246306,49357348,732358922,338497294,377888417,19329674,9752032,68443626,1728356728,3084813136]⟩,⟨[fr368,fr1,fr69,fr2,fr289,fr12,fr5,fr6,fr66,fr307,fr92,fr317,fr117,fr223,fr402,fr135,fr403],[2,792680326,94360884,3495892514,234979416,6943246306,49357348,732358922,377888417,19329674,9752032,68443626,3084813136,3283257040,1356456408,1728356728,2712898776]⟩,⟨[fr368,fr1,fr69,fr2,fr289,fr12,fr5,fr57,fr38,fr65,fr307,fr395,fr92,fr317,fr396,fr404,fr151],[2,792680326,94360884,3495878474,234979416,6943246306,49357348,263638884,732358922,14040,19329674,(-300336277),9752032,68443626,2712898776,984556088,3283257040]⟩,⟨[fr368,fr1,fr69,fr2,fr289,fr12,fr5,fr6,fr64,fr66,fr307,fr92,fr317,fr405,fr223,fr135,fr403],[2,792680326,94360884,2511336426,234979416,6943246306,49357348,732358922,984556088,377888417,19329674,9752032,68443626,1728356728,(-414211864),1728356728,2712898776]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr3,fr4,fr5,fr38,fr63,fr27,fr65,fr66,fr307,fr73,fr340],[6,2378040978,283082652,29256096,1172594024,9299062442,15978956,720917204,148072044,2197076766,790916652,6966102304,5905987388,1133665251,57989022,20829738918,205330878]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr3,fr4,fr12,fr5,fr38,fr63,fr27,fr65,fr307,fr406,fr407],[6,2378040978,283082652,29256096,1172594024,9299062442,15978956,720917204,20829738918,148072044,2197076766,790916652,6966102304,5905987388,57989022,1133665251,205330878]⟩,⟨[fr478,fr1,fr69,fr15,fr24,fr3,fr12,fr86,fr78,fr27,fr9,fr10,fr28,fr29,fr30,fr168,fr139],[4,122595464,206598124,3411753432,972497824,48957820,40000,53111064,290313984,662301152,788405968,3785808940,2302657264,(-954641475),38604192,47440584,161348512]⟩,⟨[fr478,fr1,fr69,fr15,fr24,fr3,fr86,fr78,fr27,fr9,fr10,fr28,fr29,fr30,fr168,fr73,fr148],[4,122595464,206598124,3411753432,972497824,48957820,53111064,290313984,662301152,788405968,3785808940,2302657264,(-954641475),38604192,47440584,40000,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr3,fr12,fr292,fr38,fr8,fr58,fr27,fr29,fr30,fr39,fr293,fr151,fr139],[2,61297732,103299062,483142354,24478910,20000,2307865678,603309888,455563384,16758608,1824709284,(-931559253),19302096,578551224,2307865678,1519936476,80674256]⟩,⟨[fr478,fr1,fr69,fr34,fr3,fr292,fr38,fr8,fr58,fr27,fr29,fr30,fr39,fr293,fr151,fr73,fr148],[2,61297732,103299062,483142354,24478910,2307865678,603309888,455563384,16758608,1824709284,(-931559253),19302096,578551224,2307865678,1519936476,20000,80674256]⟩,⟨[fr478,fr1,fr69,fr2,fr3,fr12,fr6,fr58,fr29,fr30,fr293,fr223,fr226,fr135,fr403,fr224,fr139],[2,61297732,103299062,938719778,24478910,20000,24758664,16758608,(-931559253),19302096,2307865678,3344645760,2307865678,1662183160,2763415022,5071294740,80674256]⟩,⟨[fr478,fr1,fr69,fr2,fr3,fr6,fr58,fr29,fr30,fr293,fr223,fr226,fr135,fr403,fr224,fr73,fr148],[2,61297732,103299062,938719778,24478910,24758664,16758608,(-931559253),19302096,2307865678,3344645760,2307865678,1662183160,2763415022,5071294740,20000,80674256]⟩,⟨[fr478,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr294,fr139],[4,122595464,206598124,345796912,848050312,3547687672,911126768,48957820,40000,502758240,1461079864,5621247836,(-876771747),38604192,607149352,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr292,fr38,fr10,fr29,fr30,fr39,fr294,fr73,fr148],[4,122595464,206598124,345796912,848050312,3547687672,911126768,48957820,502758240,1461079864,5621247836,(-876771747),38604192,607149352,50275824,40000,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr29,fr30,fr297,fr139],[4,122595464,206598124,754109280,1853566792,2353391768,48957820,40000,1508274720,853930512,2922159728,2922159728,1599181916,(-876771747),38604192,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr15,fr3,fr292,fr6,fr7,fr9,fr10,fr29,fr30,fr297,fr73,fr148],[4,122595464,206598124,754109280,1853566792,2353391768,48957820,1508274720,853930512,2922159728,2922159728,1599181916,(-876771747),38604192,50275824,40000,161348512]⟩,⟨[fr478,fr1,fr69,fr15,fr77,fr3,fr12,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr298,fr299,fr139],[4,122595464,206598124,1536767032,56160,48957820,40000,314427496,1037082788,847994152,4113029276,(-876771747),38604192,183152276,754109280,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr15,fr77,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr298,fr299,fr73,fr148],[4,122595464,206598124,1536767032,56160,48957820,314427496,1037082788,847994152,4113029276,(-876771747),38604192,183152276,754109280,50275824,40000,161348512]⟩]
private theorem frk21:FQ.allOk 16 frc21=true:=by decide +kernel
@[reducible] private noncomputable def frc22:List FQ.C:=[⟨[fr478,fr1,fr69,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr30,fr302,fr29,fr139,fr263,fr264,fr382],[488,14956646608,25204971128,461726884936,5972854040,4880000,565808642880,104179522464,921316963560,638910225188,4709711424,7072608036,(-248966272449),19684518464,530442176940,1877915016,423858899092]⟩,⟨[fr478,fr1,fr69,fr3,fr12,fr292,fr38,fr27,fr29,fr30,fr39,fr302,fr139,fr263,fr264,fr151,fr383],[127,3892405982,6559490437,1554410785,1270000,251988761600,46389285682,159727556297,(-62501278088),1225683096,19276991926,3149859520,5122815256,76511016163,3107204216,52657449463,29781380964]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr302,fr139,fr271],[1,30648866,51649531,125700663,948740633,12239455,10000,1005516480,213482628,227781692,714001256,479160812,(-244933627),9651048,12568956,40337128,102962761]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr6,fr7,fr27,fr9,fr29,fr30,fr302,fr139,fr291,fr274],[9,275839794,464845779,1298892047,15577281057,110155095,90000,1921343652,2050035228,6426011304,4312447308,644560717,86859432,12568956,363034152,67034432,9128499951]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr58,fr27,fr9,fr29,fr30,fr302,fr73,fr148],[300,9194659800,15494859300,33076874655,302743635836,3671836500,276943881360,59102575872,53507870016,205925522,226555908120,137570477940,(-64728253415),2895314400,3461798517,3000000,12101138400]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr306,fr139],[4,122595464,206598124,1096468088,2516724464,48957820,40000,3519307680,853930512,911126768,1668674152,1916643248,593665436,(-876771747),38604192,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr306,fr73,fr148],[4,122595464,206598124,1096468088,2516724464,48957820,3519307680,853930512,911126768,1668674152,1916643248,593665436,(-876771747),38604192,50275824,40000,161348512]⟩,⟨[fr478,fr1,fr69,fr15,fr24,fr3,fr12,fr86,fr78,fr27,fr9,fr10,fr28,fr59,fr60,fr168,fr131],[4,122595464,206598124,3411753432,972497824,48957820,40000,53111064,290313984,662301152,788405968,3785808940,2302657264,(-954641475),38604192,47440584,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr3,fr12,fr292,fr38,fr8,fr58,fr27,fr59,fr60,fr39,fr293,fr151,fr131],[2,61297732,103299062,483142354,24478910,20000,2307865678,603309888,455563384,16758608,1824709284,(-931559253),19302096,578551224,2307865678,1519936476,80674256]⟩,⟨[fr478,fr1,fr69,fr2,fr3,fr12,fr6,fr58,fr59,fr60,fr293,fr223,fr226,fr135,fr403,fr224,fr131],[2,61297732,103299062,938719778,24478910,20000,24758664,16758608,(-931559253),19302096,2307865678,3344645760,2307865678,1662183160,2763415022,5071294740,80674256]⟩,⟨[fr478,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr59,fr60,fr39,fr294,fr131],[4,122595464,206598124,345796912,848050312,3547687672,911126768,48957820,40000,502758240,1461079864,5621247836,(-876771747),38604192,607149352,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr59,fr60,fr297,fr131],[4,122595464,206598124,754109280,1853566792,2353391768,48957820,40000,1508274720,853930512,2922159728,2922159728,1599181916,(-876771747),38604192,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr2,fr15,fr77,fr3,fr12,fr43,fr38,fr10,fr59,fr60,fr39,fr298,fr299,fr131],[4,122595464,206598124,847994152,1536767032,56160,48957820,40000,1162421648,1461079864,4113029276,(-876771747),38604192,607149352,754109280,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr58,fr27,fr9,fr59,fr60,fr302,fr131],[300,9194659800,15494859300,33076874655,302743635836,3671836500,3000000,276943881360,59102575872,53507870016,205925522,226555908120,137570477940,(-64728253415),2895314400,3461798517,12101138400]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr59,fr60,fr306,fr131],[4,122595464,206598124,1096468088,2516724464,48957820,40000,3519307680,853930512,911126768,1668674152,1916643248,593665436,(-876771747),38604192,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr37,fr15,fr16,fr24,fr3,fr12,fr86,fr78,fr9,fr10,fr61,fr62,fr168,fr131],[4,122595464,206598124,1640356112,8017067960,662301152,972497824,48957820,40000,53111064,290313984,788405968,6088466204,954641475,38604192,47440584,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr3,fr12,fr292,fr38,fr8,fr58,fr27,fr61,fr62,fr39,fr293,fr151,fr131],[2,61297732,103299062,483142354,24478910,20000,2307865678,603309888,455563384,16758608,1824709284,931559253,19302096,578551224,2307865678,1519936476,80674256]⟩,⟨[fr478,fr1,fr69,fr2,fr3,fr12,fr6,fr58,fr61,fr62,fr293,fr223,fr226,fr135,fr403,fr224,fr131],[2,61297732,103299062,938719778,24478910,20000,24758664,16758608,931559253,19302096,2307865678,3344645760,2307865678,1662183160,2763415022,5071294740,80674256]⟩,⟨[fr478,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr61,fr62,fr39,fr294,fr131],[4,122595464,206598124,345796912,848050312,3547687672,911126768,48957820,40000,502758240,1461079864,5621247836,876771747,38604192,607149352,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr61,fr62,fr297,fr131],[4,122595464,206598124,754109280,1853566792,2353391768,48957820,40000,1508274720,853930512,2922159728,2922159728,1599181916,876771747,38604192,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr6,fr38,fr9,fr10,fr61,fr62,fr298,fr299,fr131],[4,122595464,206598124,848050312,3861610328,28080,48957820,40000,555328456,298602056,1162477808,4112973116,876771747,38604192,754137360,50275824,161348512]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr58,fr27,fr9,fr61,fr62,fr302,fr131],[300,9194659800,15494859300,33076874655,302743635836,3671836500,3000000,276943881360,59102575872,53507870016,205925522,226555908120,137570477940,64728253415,2895314400,3461798517,12101138400]⟩,⟨[fr478,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr61,fr62,fr306,fr131],[4,122595464,206598124,1096468088,2516724464,48957820,40000,3519307680,853930512,911126768,1668674152,1916643248,593665436,876771747,38604192,50275824,161348512]⟩,⟨[fr480,fr92,fr34,fr2,fr16,fr276,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr75,fr76,fr481],[1,51649531,1109007229,1755185662,1368748188,651174587,12239459,4,10000,25137912,213482628,303574676,30648866,956256410,9651048,730539936,40337128]⟩,⟨[fr480,fr92,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr71,fr72,fr73,fr75,fr76,fr413,fr340],[12,619794372,13308086748,2915153132,882601792,2751571856,2604698396,120000,301654944,2561791536,8766479184,367786392,16684473616,115812576,11371177580,167129051,484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr71,fr72,fr73,fr29,fr81,fr76,fr340],[12,619794372,13308086748,2915153132,882601792,2751571856,2604698396,120000,301654944,2561791536,8766479184,367786392,16684473616,180308677,115812576,11371177580,484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr29,fr81,fr76,fr112,fr185,fr340],[12,619794372,13308086748,2032551340,2751571856,2604698396,120000,301654944,2561791536,882601792,9649080976,180308677,115812576,11371177580,16684473616,(-367786392),484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr29,fr81,fr76,fr212,fr213,fr340],[12,619794372,13308086748,2032551340,2751571856,2604698396,120000,301654944,2561791536,882601792,9649080976,180308677,115812576,11371177580,(-16561878152),122595464,484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr71,fr29,fr81,fr76,fr217,fr218,fr340],[12,619794372,13308086748,2915153132,882601792,2751571856,2604698396,120000,301654944,2561791536,8766479184,180308677,115812576,11371177580,16316687224,367786392,484045536]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr72,fr83,fr221,fr84,fr85,fr14,fr340],[12,7994790712,13403728920,2751571856,2604698396,120000,301654944,2561791536,882601792,9649080976,367786392,6057881544,5313296036,167129051,115812576,619794372,484045536]⟩,⟨[fr480,fr1,fr2,fr3,fr13,fr5,fr6,fr7,fr63,fr8,fr277,fr107,fr329,fr104,fr482,fr151,fr278],[1,30648866,386437478,12239455,10000,25137912,213482628,651174599,272707302,1109007229,(-101306205),535472328,51649531,9651048,40337128,1672322880,378467297]⟩,⟨[fr480,fr1,fr34,fr15,fr3,fr4,fr13,fr5,fr43,fr38,fr63,fr91,fr107,fr329,fr104,fr482,fr279],[6,183893196,6043513576,1682681384,284753223,211316493,60000,150827472,610529798,1280895768,1821448056,2717838173,3212833968,309897186,57906288,242022768,6701864460]⟩]
private theorem frk22:FQ.allOk 16 frc22=true:=by decide +kernel
@[reducible] private noncomputable def frc23:List FQ.C:=[⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr91,fr107,fr329,fr104,fr482,fr223,fr135,fr282],[6,183893196,968454584,6701864460,1195477251,1122040521,60000,150827472,1280895768,180308677,3212833968,309897186,57906288,242022768,4824540488,4383239592,5685588790]⟩,⟨[fr480,fr1,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr107,fr147,fr148,fr349,fr149,fr151,fr135],[12,367786392,619794372,13308086748,13403728920,2751571856,2604698396,120000,301654944,2561791536,6425667936,180308677,115812576,484045536,11371177580,9649080976,8766479184]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr212,fr213,fr139,fr492,fr215,fr14,fr497,fr151,fr135,fr136],[12,1936909168,13403728920,2751571856,2604698396,120000,301654944,6180477008,122595464,115812576,484045536,180308677,619794372,11371177580,9649080976,8766479184,2561791536]⟩,⟨[fr480,fr2,fr15,fr3,fr13,fr5,fr6,fr166,fr212,fr213,fr139,fr492,fr215,fr14,fr497,fr135,fr499],[12,13403728920,11188506192,146873460,120000,301654944,2561791536,7814095188,6180477008,122595464,115812576,484045536,(-1122040521),619794372,13308086748,8766479184,12355702752]⟩,⟨[fr480,fr34,fr2,fr3,fr13,fr5,fr6,fr212,fr213,fr139,fr492,fr215,fr14,fr497,fr151,fr135,fr507],[3,1135401891,5304456027,36718365,30000,75413736,640447884,1545119252,30648866,28953144,121011384,207870819,154948593,2191619796,5016968640,2191619796,1953523797]⟩,⟨[fr515,fr1,fr23,fr34,fr289,fr12,fr35,fr6,fr521,fr7,fr522,fr27,fr9,fr10,fr29,fr30,fr56],[2,262059844,105221734,545874217,38041666,20000,732909104,336042360,1018998466,195369768,1018998466,830610548,695914788,553706528,(-423234006),50752822,25027251]⟩,⟨[fr523,fr70,fr37,fr2,fr15,fr77,fr3,fr4,fr13,fr5,fr6,fr78,fr72,fr73,fr79,fr75,fr80],[5,263054335,1266006835,2498891144,1284522778,1575038156,2057922307,2153026472,50000,125136255,840105900,997049840,655149610,3868264087,263463331,126882055,2572087996]⟩,⟨[fr523,fr70,fr2,fr16,fr289,fr13,fr86,fr38,fr71,fr78,fr72,fr74,fr83,fr221,fr87,fr88,fr89],[1,52610867,2449522046,931626411,19020833,10000,25027251,168021180,187105791,25027251,131029922,521167137,255182381,242938519,1077725296,136535250,25376411]⟩,⟨[fr523,fr70,fr2,fr16,fr289,fr13,fr86,fr38,fr71,fr78,fr72,fr74,fr83,fr221,fr87,fr90,fr81],[1,52610867,2449522046,931626411,19020833,10000,25027251,168021180,187105791,25027251,131029922,521167137,255182381,242938519,1077725296,136535250,25376411]⟩,⟨[fr523,fr1,fr2,fr16,fr289,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr91,fr92,fr96,fr94,fr97],[3,393089766,1512060991,339019901,57062499,30000,75081753,504063540,786562632,3985539083,759604101,(-1037768976),777398284,157832601,1286043998,76129233,1286043998]⟩,⟨[fr523,fr1,fr2,fr16,fr289,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr91,fr101,fr14,fr100,fr97],[3,393089766,1512060991,339019901,57062499,30000,75081753,504063540,786562632,3985539083,759604101,(-1037768976),777398284,1286043998,157832601,76129233,1286043998]⟩,⟨[fr523,fr1,fr2,fr16,fr289,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr91,fr105,fr103,fr104,fr97],[3,393089766,1512060991,339019901,57062499,30000,75081753,504063540,786562632,3985539083,759604101,(-1037768976),777398284,1286043998,157832601,76129233,1286043998]⟩,⟨[fr523,fr37,fr2,fr289,fr13,fr5,fr6,fr38,fr63,fr72,fr277,fr91,fr225,fr115,fr112,fr116,fr97],[6,1519208202,4426168770,114124998,60000,150163506,70491447,937635633,1714108158,786179532,(-361429794),983427182,3027925406,315665202,1558668114,152258466,772440600]⟩,⟨[fr523,fr1,fr70,fr15,fr3,fr4,fr13,fr5,fr38,fr78,fr73,fr74,fr129,fr124,fr125,fr59,fr126],[2,262059844,105221734,3909165895,2430192021,258160285,20000,50054502,336042360,174791696,1787232188,1611439435,1105036701,1254965993,(-1279828397),508636997,50752822]⟩,⟨[fr523,fr1,fr70,fr2,fr15,fr3,fr13,fr5,fr38,fr78,fr73,fr129,fr125,fr130,fr131,fr132,fr133],[1,131029922,52610867,62005848,152057522,845773299,10000,25027251,168021180,87395848,653373525,432397066,(-519792914),129717785,25376411,685598433,676639575]⟩,⟨[fr523,fr1,fr70,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr78,fr74,fr125,fr107,fr130,fr131,fr134],[3,393089766,157832601,1621297159,4053815638,807731633,864794132,30000,75081753,504063540,262187544,1273415698,(-262187544),634261821,172954822,76129233,2135108756]⟩,⟨[fr523,fr1,fr15,fr3,fr13,fr5,fr6,fr7,fr78,fr73,fr74,fr129,fr125,fr138,fr92,fr139,fr343],[2,262059844,5164131888,2688352306,20000,50054502,336042360,2318332404,1171597404,4297164174,1869599720,1363196986,(-2534794390),508636997,105221734,50752822,2509931986]⟩,⟨[fr523,fr1,fr37,fr2,fr289,fr13,fr5,fr6,fr125,fr107,fr138,fr92,fr139,fr344,fr151,fr135,fr284],[1,131029922,253201367,1772573279,19020833,10000,25027251,168021180,777398284,1941008871,(-86480748),52610867,25376411,2153026472,1664926590,598229904,777398284]⟩,⟨[fr523,fr1,fr37,fr2,fr289,fr13,fr5,fr6,fr73,fr125,fr138,fr92,fr139,fr151,fr135,fr285,fr348],[1,131029922,253201367,1772573279,19020833,10000,25027251,168021180,212017601,(-299114952),182647561,52610867,25376411,1664926590,598229904,299114952,1076513236]⟩,⟨[fr523,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr125,fr138,fr92,fr139,fr136,fr137],[5,655149610,1266006835,2498891144,287472938,2057922307,2153026472,50000,125136255,2991149520,3213114477,(-2572087996),644109496,263054335,126882055,840105900,2572087996]⟩,⟨[fr523,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr73,fr74,fr125,fr138,fr92,fr139,fr223,fr226,fr135],[5,655149610,3764897979,2057922307,2153026472,50000,125136255,840105900,3213114477,1266006835,(-2572087996),644109496,263054335,126882055,(-1553479773),(-2572087996),2991149520]⟩,⟨[fr523,fr1,fr2,fr3,fr13,fr5,fr6,fr73,fr129,fr125,fr147,fr14,fr148,fr149,fr151,fr135,fr150],[1,131029922,236797544,758377451,10000,25027251,168021180,391185981,388699142,(-388699142),107868823,52610867,25376411,851431271,110130022,598229904,641900509]⟩,⟨[fr523,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr125,fr147,fr14,fr148,fr136,fr137],[5,655149610,1266006835,2498891144,287472938,2057922307,2153026472,50000,125136255,2991149520,3213114477,(-2572087996),644109496,263054335,126882055,840105900,2572087996]⟩,⟨[fr523,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr73,fr74,fr125,fr147,fr14,fr148,fr223,fr226,fr135],[5,655149610,3764897979,2057922307,2153026472,50000,125136255,840105900,3213114477,1266006835,(-2572087996),644109496,263054335,126882055,(-1553479773),(-2572087996),2991149520]⟩,⟨[fr523,fr1,fr70,fr34,fr15,fr289,fr13,fr78,fr74,fr165,fr166,fr107,fr90,fr181,fr168,fr170,fr524],[3,393089766,157832601,8361712189,25323383928,57062499,30000,912896070,2056867500,179162435,6837100032,441987169,1010259774,76129233,75081753,7619019990,847408014]⟩,⟨[fr523,fr1,fr70,fr34,fr15,fr289,fr13,fr86,fr78,fr74,fr165,fr166,fr107,fr90,fr181,fr170,fr525],[3,393089766,157832601,1646066504,8630207511,57062499,30000,75081753,262187544,430096185,62368597,3233175888,909162521,409605750,76129233,2113024770,504063540]⟩,⟨[fr523,fr1,fr70,fr15,fr289,fr13,fr86,fr74,fr125,fr182,fr107,fr90,fr181,fr168,fr172,fr135,fr526],[4,524119688,210443468,8947543288,76083332,40000,62770964,15607249648,249461164,4150328576,18645085844,4569339555,101505644,37338040,6044325864,2019539216,14897976940]⟩,⟨[fr523,fr1,fr70,fr37,fr2,fr289,fr13,fr125,fr107,fr527,fr181,fr168,fr151,fr172,fr135,fr528,fr524],[4,524119688,210443468,2905180064,7090293116,76083332,40000,500545020,2545939252,806884057,101505644,100109004,6659706360,1391829576,3651584280,8615588356,1129877352]⟩,⟨[fr523,fr1,fr70,fr37,fr2,fr289,fr13,fr86,fr125,fr107,fr527,fr181,fr151,fr172,fr135,fr528,fr525],[4,524119688,210443468,3305616080,3986913992,76083332,40000,100109004,100109004,1745067220,506557045,101505644,6659706360,2192701608,1048750176,4210792180,672084720]⟩,⟨[fr523,fr1,fr70,fr16,fr289,fr13,fr86,fr57,fr165,fr125,fr107,fr90,fr181,fr168,fr151,fr532,fr533],[1,131029922,52610867,177318177,19020833,10000,15692741,504884804,487805495,1525781776,1486553875,211211330,25376411,9334510,1487608413,803372153,1276871475]⟩,⟨[fr523,fr1,fr70,fr37,fr289,fr13,fr86,fr57,fr74,fr125,fr182,fr107,fr90,fr181,fr168,fr151,fr534],[1,131029922,52610867,1489797694,19020833,10000,15692741,504884804,177318177,62365291,292683297,1681676073,211211330,25376411,9334510,1487608413,766182619]⟩,⟨[fr523,fr1,fr70,fr34,fr15,fr77,fr289,fr13,fr38,fr73,fr165,fr166,fr90,fr181,fr39,fr170,fr538],[3,393089766,157832601,4753776014,4333999638,2985524985,57062499,30000,897344856,2822063071,995174995,2332194852,259442244,76129233,393281316,6508555110,75081753]⟩]
private theorem frk23:FQ.allOk 16 frc23=true:=by decide +kernel
@[reducible] private noncomputable def frc24:List FQ.C:=[⟨[fr523,fr1,fr70,fr289,fr13,fr38,fr74,fr125,fr107,fr90,fr181,fr39,fr171,fr169,fr172,fr151,fr356],[31,4061927582,1630936877,589645823,310000,9272563512,154323901,44849730277,101672041947,15800925938,786668741,4063906932,31729707527,1312002275,24034789051,51458400389,1848159769]⟩,⟨[fr523,fr1,fr70,fr37,fr2,fr289,fr13,fr38,fr125,fr107,fr90,fr181,fr39,fr171,fr172,fr151,fr364],[1,131029922,52610867,851431271,1772573279,19020833,10000,299114952,388699142,1163610587,86480748,25376411,131093772,388699142,986929046,1664926590,25027251]⟩,⟨[fr523,fr1,fr70,fr2,fr289,fr13,fr6,fr74,fr125,fr107,fr90,fr181,fr169,fr172,fr223,fr226,fr135],[2,262059844,105221734,8307547734,38041666,20000,336042360,5813545718,2555886608,5884197822,423234006,50752822,25027251,5307142984,(-2483692538),2305614098,1196459808]⟩,⟨[fr523,fr1,fr70,fr2,fr289,fr13,fr38,fr125,fr107,fr90,fr181,fr39,fr173,fr151,fr259,fr196,fr201],[18,2358538596,946995606,14870148580,342374994,180000,5384069136,7081550520,21114922494,3809106054,456775398,2359687896,12133494170,26180743838,11092331022,15921428952,225245259]⟩,⟨[fr523,fr1,fr70,fr2,fr289,fr13,fr38,fr165,fr125,fr107,fr90,fr181,fr39,fr173,fr151,fr172,fr202],[18,2358538596,946995606,6512994310,342374994,180000,5384069136,9920112414,27507884652,22287141102,3809106054,456775398,2359687896,2408751524,36882335324,1758327912,225245259]⟩,⟨[fr523,fr1,fr70,fr37,fr2,fr289,fr13,fr38,fr74,fr165,fr125,fr107,fr90,fr181,fr39,fr179,fr180],[3,393089766,157832601,2661778510,186347163,57062499,30000,897344856,4994779770,2849811877,7880972214,5521333829,1010259774,76129233,393281316,1043872182,75081753]⟩,⟨[fr523,fr1,fr70,fr2,fr289,fr13,fr86,fr71,fr78,fr74,fr165,fr125,fr166,fr107,fr81,fr183,fr168],[27,3537807894,1420493409,12641963454,513562491,270000,423704007,1216438779,4138483643,21568037876,13047738110,36688593544,4507514408,31613966829,685163097,5702705910,252031770]⟩,⟨[fr523,fr1,fr70,fr2,fr15,fr289,fr13,fr38,fr165,fr125,fr166,fr107,fr81,fr183,fr39,fr171,fr169],[6,786179532,315665202,3694071266,4619232940,114124998,60000,1794689712,45245554,2451007948,3652198120,7038307498,152258466,1269702018,786562632,1564453756,75081753]⟩,⟨[fr523,fr1,fr70,fr2,fr289,fr13,fr38,fr71,fr74,fr125,fr166,fr182,fr107,fr81,fr183,fr39,fr174],[6,786179532,315665202,2192436206,114124998,60000,1146281616,1296816192,1627272452,(-750817530),2141776489,1555667185,7038307498,152258466,1269702018,138154536,75081753]⟩,⟨[fr523,fr1,fr70,fr37,fr2,fr289,fr13,fr38,fr74,fr165,fr125,fr107,fr81,fr183,fr39,fr179,fr180],[3,393089766,157832601,2661778510,186347163,57062499,30000,897344856,4994779770,2849811877,7880972214,5521333829,76129233,1010259774,393281316,1043872182,75081753]⟩,⟨[fr523,fr70,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr78,fr129,fr125,fr184,fr185,fr139,fr186],[5,263054335,3401115591,363782388,724452178,4193031063,17917716,50000,125136255,840105900,436979240,2135108756,(-2572087996),(-3868264087),(-655149610),126882055,644109496]⟩,⟨[fr523,fr70,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr78,fr129,fr125,fr184,fr185,fr139,fr187],[5,263054335,3401115591,363782388,724452178,4193031063,17917716,50000,125136255,840105900,436979240,2135108756,(-2572087996),(-3868264087),(-655149610),126882055,644109496]⟩,⟨[fr523,fr70,fr37,fr15,fr289,fr13,fr86,fr38,fr78,fr74,fr165,fr125,fr166,fr184,fr185,fr139,fr188],[3,157832601,1171299856,178108431,57062499,30000,75081753,504063540,262187544,430096185,766710187,2113024770,1120151118,1924755935,(-393089766),76129233,409605750]⟩,⟨[fr523,fr70,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr38,fr78,fr129,fr125,fr212,fr213,fr139,fr214],[15,789163005,10203346773,1091347164,2173356534,12579093189,53753148,150000,375408765,2520317700,1310937720,6405326268,(-7716263988),(-10949642651),655149610,380646165,1932328488]⟩,⟨[fr523,fr37,fr2,fr13,fr5,fr6,fr38,fr78,fr165,fr129,fr125,fr166,fr212,fr213,fr139,fr215,fr92],[84,35554129104,74858783268,840000,2102289084,2091997620,12021781500,8735916312,13486339290,798874986,30924226572,31980604326,33007253804,3668837816,2131618524,(-6864945339),4419312828]⟩,⟨[fr523,fr70,fr37,fr15,fr289,fr13,fr86,fr38,fr78,fr74,fr165,fr125,fr166,fr212,fr213,fr139,fr216],[3,157832601,1171299856,178108431,57062499,30000,75081753,504063540,262187544,430096185,766710187,2113024770,1120151118,2055785857,131029922,76129233,409605750]⟩,⟨[fr523,fr70,fr37,fr2,fr15,fr3,fr13,fr5,fr38,fr78,fr72,fr165,fr129,fr125,fr166,fr218,fr139],[3,157832601,1546883017,1742630964,348666270,980706477,30000,75081753,504063540,262187544,133281701,268394428,518884488,24111252,751430136,259808065,76129233]⟩,⟨[fr542,fr1,fr2,fr3,fr12,fr5,fr6,fr7,fr8,fr9,fr10,fr64,fr11,fr13,fr14,fr42,fr77],[2,471555576,1179657553,6533240,267443998,50212298,448088084,389831129,1089735183,389831129,1280354708,14040,(-1116241070),102509146,89098766,13676136,44570666]⟩,⟨[fr542,fr1,fr2,fr3,fr5,fr6,fr7,fr8,fr9,fr10,fr64,fr11,fr13,fr14,fr42,fr73,fr340],[2,471555576,1179657553,6533240,50212298,448088084,389831129,1089735183,389831129,1280354708,14040,(-1116241070),102509146,89098766,13676136,267443998,44570666]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr6,fr7,fr27,fr9,fr29,fr89,fr317,fr272,fr273],[4,943111152,205018292,178197532,1798175156,7862057228,13066480,534887996,896176168,2959132624,762534260,2959132624,82056819,27352272,89141332,100424596,2560737496]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr5,fr307,fr395,fr92,fr317,fr396,fr151,fr135,fr136],[12,2829333456,615054876,5121390752,13616356416,2599936936,2560737496,1604663988,301273788,82056816,(-640184365),534592596,267423996,11438135368,9799448540,8877397872,2688528504]⟩,⟨[fr542,fr1,fr69,fr2,fr276,fr3,fr12,fr5,fr6,fr66,fr307,fr92,fr317,fr396,fr151,fr135,fr397],[4,943111152,205018292,4538785472,2560737496,13066480,534887996,100424596,896176168,3,27352272,178197532,89141332,5519842040,6680799508,2959132624,2560709416]⟩,⟨[fr542,fr1,fr69,fr2,fr276,fr3,fr12,fr5,fr6,fr307,fr395,fr92,fr317,fr396,fr151,fr135,fr278],[4,943111152,205018292,7099494888,28080,13066480,534887996,100424596,896176168,27352272,(-640177351),178197532,89141332,5519842040,6680799508,2959132624,2560709416]⟩,⟨[fr542,fr1,fr69,fr34,fr15,fr3,fr4,fr12,fr5,fr6,fr27,fr66,fr307,fr92,fr317,fr135,fr279],[4,943111152,205018292,4339559828,5539222944,2773001540,2759935060,534887996,100424596,896176168,1180282212,739783159,27352272,178197532,89141332,2959132624,5719067684]⟩,⟨[fr542,fr1,fr69,fr2,fr3,fr12,fr5,fr6,fr66,fr307,fr92,fr317,fr223,fr402,fr135,fr403,fr117],[4,943111152,205018292,7099522968,13066480,534887996,100424596,896176168,739783159,27352272,178197532,89141332,6680799508,2759935060,2959132624,5519842040,5719067684]⟩,⟨[fr542,fr1,fr69,fr2,fr3,fr12,fr5,fr6,fr64,fr66,fr307,fr92,fr317,fr223,fr135,fr403,fr405],[4,943111152,205018292,4538785472,13066480,534887996,100424596,896176168,2560737496,739783159,27352272,178197532,89141332,(-1399808108),2959132624,5519842040,2959132624]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr5,fr38,fr63,fr27,fr64,fr65,fr66,fr307,fr73,fr340],[4,943111152,205018292,178197532,1626956948,5472537940,13066480,100424596,896176168,1166780288,3892885092,1393957208,2959132624,739783159,27352272,534887996,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr5,fr38,fr63,fr27,fr64,fr65,fr307,fr406,fr407],[4,943111152,205018292,178197532,1626956948,5472537940,13066480,534887996,100424596,896176168,1166780288,3892885092,1393957208,2959132624,27352272,739783159,89141332]⟩,⟨[fr565,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr12,fr86,fr106,fr9,fr10,fr29,fr30,fr189,fr139],[4,150642104,229646676,418726296,4874491072,767054573,262384540,428642568,400,65814835,1175743991,247709332,5687127368,(-883850049),115665052,39313941,61190320]⟩,⟨[fr565,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr86,fr106,fr9,fr10,fr29,fr30,fr189,fr73,fr148],[4,150642104,229646676,418726296,4874491072,767054573,262384540,428642568,65814835,1175743991,247709332,5687127368,(-883850049),115665052,39313941,400,61190320]⟩,⟨[fr565,fr1,fr69,fr15,fr24,fr3,fr12,fr106,fr9,fr10,fr290,fr28,fr29,fr30,fr291,fr189,fr139],[12,451926312,688940028,11847856100,2295914919,1285927704,1200,1947675933,2322684036,14094017506,1576931640,1393057358,(-2914809487),346995156,65814835,117941823,183570960]⟩,⟨[fr565,fr1,fr69,fr15,fr24,fr3,fr106,fr9,fr10,fr290,fr28,fr29,fr30,fr291,fr189,fr73,fr148],[12,451926312,688940028,11847856100,2295914919,1285927704,1947675933,2322684036,14094017506,1576931640,1393057358,(-2914809487),346995156,65814835,117941823,1200,183570960]⟩]
private theorem frk24:FQ.allOk 16 frc24=true:=by decide +kernel
@[reducible] private noncomputable def frc25:List FQ.C:=[⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr291,fr293,fr139],[12,451926312,688940028,2390568856,6777873684,1285927704,1200,12346333584,471767292,3412411608,7852997208,6566274888,(-5609346973),346995156,105128776,13923265224,183570960]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr291,fr293,fr73,fr148],[12,451926312,688940028,2390568856,6777873684,1285927704,12346333584,471767292,3412411608,7852997208,6566274888,(-5609346973),346995156,105128776,13923265224,1200,183570960]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr292,fr38,fr9,fr10,fr29,fr30,fr39,fr294,fr139],[4,150642104,229646676,1314173700,692913252,5613223320,428642568,400,525643880,482552492,1137470536,5692376168,(-884724849),115665052,325296728,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr292,fr38,fr9,fr10,fr29,fr30,fr39,fr294,fr73,fr148],[4,150642104,229646676,1314173700,692913252,5613223320,428642568,525643880,482552492,1137470536,5692376168,(-884724849),115665052,325296728,52564388,400,61190320]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr24,fr3,fr12,fr292,fr38,fr10,fr28,fr29,fr30,fr39,fr139,fr300],[4,150642104,229646676,872959500,692913252,1137470536,428642568,400,525643880,1620023028,4023235044,1669141124,(-884724849),115665052,1462767264,61190320,52564388]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr566,fr301],[4,150642104,229646676,692913252,184418968,2188758296,428642568,400,525643880,1620023028,3589800648,(-884724849),115665052,1462767264,61190320,611762656,52564388]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr29,fr30,fr39,fr297,fr139,fr566,fr303],[4,150642104,229646676,1218557132,184418968,2714402176,428642568,400,1620023028,3589800648,(-884724849),115665052,1462767264,26282194,61190320,743173626,26282194]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr566,fr304],[12,451926312,688940028,2078739756,553256904,6566274888,1285927704,1200,1051287760,4860069084,10769401944,(-2654174547),346995156,4388301792,183570960,1309644088,26282194]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr566,fr305],[12,451926312,688940028,2078739756,2655832424,6566274888,1285927704,1200,525643880,4860069084,11820689704,(-2654174547),346995156,4388301792,183570960,258356328,13141097]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr3,fr12,fr38,fr9,fr10,fr28,fr29,fr30,fr39,fr139,fr567,fr300],[4,150642104,229646676,872959500,1218557132,428642568,400,482552492,1137470536,2885764508,2806611660,(-884724849),115665052,325296728,61190320,525643880,52564388]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr139,fr567,fr301],[4,150642104,229646676,1576995640,1218557132,4561935560,428642568,400,157255764,1137470536,2188758296,3589800648,(-884724849),115665052,61190320,525643880,52564388]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr297,fr139,fr303],[4,150642104,229646676,1971228550,1218557132,5613223320,428642568,400,157255764,2188758296,2714402176,3589800648,(-884724849),115665052,26282194,61190320,26282194]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr139,fr567,fr304],[12,451926312,688940028,5256630800,3130027516,13685806680,1285927704,1200,471767292,3412411608,6566274888,10769401944,(-2654174547),346995156,183570960,1051287760,26282194]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr8,fr10,fr29,fr30,fr39,fr139,fr567,fr305],[12,451926312,688940028,2346027308,2655832424,6307918560,1285927704,1200,4730890920,258356328,11820689704,(-2654174547),346995156,4259123628,183570960,525643880,13141097]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr15,fr3,fr292,fr6,fr7,fr9,fr10,fr29,fr30,fr297,fr73,fr148],[4,150642104,229646676,788401820,1744201012,2459360040,428642568,1576931640,157255764,3240046056,3240046056,1487225128,(-884724849),115665052,52564388,400,61190320]⟩,⟨[fr565,fr1,fr69,fr15,fr77,fr3,fr12,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr298,fr299,fr139],[4,150642104,229646676,1235962728,128000,428642568,400,707315224,1273630402,692785252,4115572528,(-884724849),115665052,1116374638,788401820,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr15,fr77,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr298,fr299,fr73,fr148],[4,150642104,229646676,1235962728,128000,428642568,707315224,1273630402,692785252,4115572528,(-884724849),115665052,1116374638,788401820,52564388,400,61190320]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr300],[4,150642104,229646676,2542100624,692913252,3338282248,1137470536,428642568,400,525643880,1620023028,5692376168,(-884724849),115665052,1462767264,61190320,52564388]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr8,fr10,fr29,fr30,fr39,fr139,fr301],[4,150642104,229646676,81150596,184418968,1576995640,428642568,400,525643880,1314141700,611762656,3589800648,(-884724849),115665052,1156885936,61190320,52564388]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr302,fr139,fr303],[44,1657063144,2526113436,9198977412,6551441120,24076341256,4715068248,4400,17820253308,41749223364,1943734804,(-9731973339),1272315572,16090439904,157693164,673093520,420515104]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr8,fr10,fr29,fr30,fr39,fr139,fr304],[12,451926312,688940028,769095668,553256904,5256630800,1285927704,1200,1051287760,4205247040,1309644088,10769401944,(-2654174547),346995156,3733479748,183570960,26282194]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr8,fr10,fr29,fr30,fr39,fr139,fr305],[12,451926312,688940028,1820383428,2655832424,6307918560,1285927704,1200,525643880,4730890920,258356328,11820689704,(-2654174547),346995156,4259123628,183570960,13141097]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr291,fr302,fr73,fr148],[300,11298157800,17223500700,53962860890,273871331280,32148192600,273850176540,11794182300,85310290200,196324930200,164156872200,(-64815987695),8674878900,307675196,3480816306,30000,4589274000]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr306,fr139,fr303],[20,753210520,1148233380,3464566260,3623036180,10943791480,2143212840,2000,8100115140,19299473910,1277748730,(-4423624245),578325260,7313836320,78846582,305951600,183975358]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr306,fr73,fr148],[4,150642104,229646676,1145186340,2438704252,428642568,3679507160,157255764,1137470536,1745791000,2188758296,435937368,(-884724849),115665052,52564388,400,61190320]⟩,⟨[fr565,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr12,fr86,fr106,fr9,fr10,fr59,fr60,fr189,fr131],[4,150642104,229646676,418726296,4874491072,767054573,262384540,428642568,400,65814835,1175743991,247709332,5687127368,(-883850049),115665052,39313941,61190320]⟩,⟨[fr565,fr1,fr69,fr15,fr24,fr3,fr12,fr106,fr9,fr10,fr290,fr28,fr59,fr60,fr291,fr189,fr131],[12,451926312,688940028,11847856100,2295914919,1285927704,1200,1947675933,2322684036,14094017506,1576931640,1393057358,(-2914809487),346995156,65814835,117941823,183570960]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr59,fr60,fr291,fr293,fr131],[12,451926312,688940028,2390568856,6777873684,1285927704,1200,12346333584,471767292,3412411608,7852997208,6566274888,(-5609346973),346995156,105128776,13923265224,183570960]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr292,fr38,fr9,fr10,fr59,fr60,fr39,fr294,fr131],[4,150642104,229646676,1314173700,692913252,5613223320,428642568,400,525643880,482552492,1137470536,5692376168,(-884724849),115665052,325296728,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr59,fr60,fr297,fr131],[4,150642104,229646676,788401820,1744201012,2459360040,428642568,400,1576931640,157255764,3240046056,3240046056,1487225128,(-884724849),115665052,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr15,fr77,fr3,fr12,fr43,fr38,fr8,fr10,fr59,fr60,fr39,fr298,fr299,fr131],[4,150642104,229646676,1235962728,128000,428642568,400,707315224,1273630402,692785252,4115572528,(-884724849),115665052,1116374638,788401820,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr59,fr60,fr291,fr302,fr131],[300,11298157800,17223500700,53962860890,273871331280,32148192600,30000,273850176540,11794182300,85310290200,196324930200,164156872200,(-64815987695),8674878900,307675196,3480816306,4589274000]⟩]
private theorem frk25:FQ.allOk 16 frc25=true:=by decide +kernel
@[reducible] private noncomputable def frc26:List FQ.C:=[⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr59,fr60,fr306,fr131],[4,150642104,229646676,1145186340,2438704252,428642568,400,3679507160,157255764,1137470536,1745791000,2188758296,435937368,(-884724849),115665052,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr12,fr86,fr78,fr106,fr10,fr61,fr62,fr189,fr131],[12,451926312,688940028,513050892,13632635888,3044291715,291734956,1285927704,1200,197444505,495418664,3527231973,17061382104,2651550147,346995156,117941823,183570960]⟩,⟨[fr565,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr12,fr78,fr106,fr10,fr61,fr62,fr291,fr189,fr131],[12,451926312,688940028,2224236602,17844785328,1464735675,28475616,1285927704,1200,1548456024,1947675933,18640938144,2914809487,346995156,65814835,117941823,183570960]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr61,fr62,fr291,fr293,fr131],[12,451926312,688940028,2390568856,6777873684,1285927704,1200,12346333584,471767292,3412411608,7852997208,6566274888,5609346973,346995156,105128776,13923265224,183570960]⟩,⟨[fr565,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr292,fr38,fr9,fr10,fr61,fr62,fr39,fr294,fr131],[4,150642104,229646676,1314173700,692913252,5613223320,428642568,400,525643880,482552492,1137470536,5692376168,884724849,115665052,325296728,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr61,fr62,fr297,fr131],[4,150642104,229646676,788401820,1744201012,2459360040,428642568,400,1576931640,157255764,3240046056,3240046056,1487225128,884724849,115665052,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr43,fr38,fr10,fr61,fr62,fr39,fr298,fr299,fr131],[4,150642104,229646676,692913252,1235706728,64000,428642568,400,1400228476,1620023028,4115444528,884724849,115665052,1462767264,788465820,52564388,61190320]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr61,fr62,fr291,fr302,fr131],[300,11298157800,17223500700,53962860890,273871331280,32148192600,30000,273850176540,11794182300,85310290200,196324930200,164156872200,64815987695,8674878900,307675196,3480816306,4589274000]⟩,⟨[fr565,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr61,fr62,fr306,fr131],[4,150642104,229646676,1145186340,2438704252,428642568,400,3679507160,157255764,1137470536,1745791000,2188758296,435937368,884724849,115665052,52564388,61190320]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr73,fr74,fr75,fr76,fr413,fr340],[12,688940028,6504049400,12005491940,3824440592,2538512888,1200,315386328,8776603584,471767292,451926312,17989158160,10831495432,346995156,12258651056,848971931,183570960]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr73,fr74,fr29,fr81,fr76,fr340],[12,688940028,6504049400,12005491940,3824440592,2538512888,1200,315386328,8776603584,471767292,451926312,17989158160,10831495432,192013537,346995156,12258651056,183570960]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr81,fr76,fr112,fr185,fr340],[12,688940028,6504049400,12005491940,3824440592,2538512888,1200,315386328,8776603584,471767292,10831495432,192013537,346995156,12258651056,17989158160,(-451926312),183570960]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr81,fr76,fr212,fr213,fr340],[12,688940028,6504049400,12005491940,3824440592,2538512888,1200,315386328,8776603584,471767292,10831495432,192013537,346995156,12258651056,(-17838516056),150642104,183570960]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr81,fr76,fr217,fr218,fr340],[12,688940028,6504049400,12005491940,3824440592,2538512888,1200,315386328,8776603584,471767292,10831495432,192013537,346995156,12258651056,17537231848,451926312,183570960]⟩,⟨[fr570,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr73,fr74,fr83,fr84,fr85,fr14,fr340],[12,6504049400,24264142996,3824440592,2538512888,1200,315386328,8776603584,471767292,451926312,5730507104,10831495432,12258651056,848971931,346995156,688940028,183570960]⟩,⟨[fr570,fr1,fr37,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr106,fr74,fr91,fr107,fr329,fr104,fr482],[6,225963156,3252024700,9702036956,3699290986,1720206759,1077242907,600,157693164,235883646,2430034542,5415747716,192013537,3490035132,344470014,173497578,91785480]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr130,fr131,fr317,fr134,fr135],[12,451926312,688940028,18762700456,24264142996,3824440592,2538512888,1200,315386328,471767292,10831495432,6980070264,192013537,346995156,183570960,12258651056,9720138168]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr71,fr107,fr130,fr131,fr317,fr163,fr136,fr576],[12,451926312,688940028,17335544832,13432647564,3824440592,2538512888,1200,315386328,10831495432,6980070264,192013537,346995156,183570960,1111357264,471767292,12258651056]⟩,⟨[fr570,fr1,fr92,fr2,fr3,fr4,fr13,fr5,fr6,fr107,fr147,fr148,fr349,fr149,fr135,fr150,fr151],[12,451926312,688940028,13432647564,3824440592,2538512888,1200,315386328,471767292,6980070264,192013537,346995156,183570960,29594195888,9720138168,17335544832,10831495432]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr3,fr13,fr5,fr6,fr74,fr107,fr147,fr148,fr349,fr135,fr159,fr160],[4,150642104,229646676,4561891560,14011244404,428642568,400,105128776,157255764,6995182328,2326690088,(-359080969),115665052,61190320,3240046056,5778558944,2538512888]⟩,⟨[fr570,fr1,fr92,fr37,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr147,fr148,fr349,fr135,fr161],[4,150642104,229646676,4126738604,6213711900,3317922040,2889279472,400,105128776,157255764,1651776340,2326690088,1085558767,115665052,61190320,3240046056,6129325528]⟩,⟨[fr612,fr1,fr69,fr15,fr24,fr3,fr12,fr86,fr106,fr8,fr9,fr10,fr290,fr29,fr30,fr189,fr139],[12,404389920,692415012,11964093772,3667149649,1010292612,1200,196833603,3395508923,54888208,665307932,15776904348,784718508,(-2714384688),102863988,117576981,528890196]⟩,⟨[fr612,fr1,fr69,fr15,fr24,fr3,fr86,fr106,fr8,fr9,fr10,fr290,fr29,fr30,fr189,fr73,fr148],[12,404389920,692415012,11964093772,3667149649,1010292612,196833603,3395508923,54888208,665307932,15776904348,784718508,(-2714384688),102863988,117576981,1200,528890196]⟩,⟨[fr612,fr1,fr69,fr15,fr24,fr3,fr12,fr106,fr9,fr10,fr290,fr28,fr29,fr30,fr291,fr189,fr139],[12,404389920,692415012,11811425384,2119924929,1010292612,1200,1875728307,2212532652,14153345434,1572052920,1623558914,(-2976829492),102863988,65611201,117576981,528890196]⟩,⟨[fr612,fr1,fr69,fr15,fr24,fr3,fr106,fr9,fr10,fr290,fr28,fr29,fr30,fr291,fr189,fr73,fr148],[12,404389920,692415012,11811425384,2119924929,1010292612,1875728307,2212532652,14153345434,1572052920,1623558914,(-2976829492),102863988,65611201,117576981,1200,528890196]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr291,fr293,fr139],[12,404389920,692415012,2045656456,7366237980,1010292612,1200,12645878028,470307924,3064080048,8503959012,6208185888,(-5747465689),102863988,104803528,14217930948,528890196]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr291,fr293,fr73,fr148],[12,404389920,692415012,2045656456,7366237980,1010292612,12645878028,470307924,3064080048,8503959012,6208185888,(-5747465689),102863988,104803528,14217930948,1200,528890196]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr292,fr38,fr9,fr10,fr29,fr30,fr39,fr294,fr139],[1,33699160,57701251,327527025,167198734,1398983087,84191051,100,131004410,134338818,255340004,1446836399,(-226416716),8571999,95146491,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr3,fr292,fr38,fr9,fr10,fr29,fr30,fr39,fr294,fr73,fr148],[1,33699160,57701251,327527025,167198734,1398983087,84191051,131004410,134338818,255340004,1446836399,(-226416716),8571999,95146491,13100441,100,44074183]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr24,fr3,fr12,fr292,fr38,fr10,fr28,fr29,fr30,fr39,fr139,fr300],[2,67398320,115402502,435110653,334397468,510680008,168382102,200,262008820,779357644,2005369719,888303079,(-452833432),17143998,700972990,88148366,26200882]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr566,fr301],[1,33699160,57701251,167198734,102276619,517348824,84191051,100,131004410,389678822,922818759,(-226416716),8571999,350486495,44074183,124319594,13100441]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr29,fr30,fr39,fr297,fr139,fr566,fr303],[2,67398320,115402502,596406288,204553238,1296706468,168382102,200,779357644,1845637518,(-452833432),17143998,700972990,13100441,88148366,314141393,13100441]⟩]
private theorem frk26:FQ.allOk 16 frc26=true:=by decide +kernel
@[reducible] private noncomputable def frc27:List FQ.C:=[⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr566,fr304],[6,202194960,346207506,1003192404,613659714,3104092944,505146306,600,524017640,2338072932,5536912554,(-1358500296),51431994,2102918970,264445098,483908744,13100441]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr305],[12,404389920,692415012,80217792,2006384808,3323389988,6208185888,1010292612,1200,524017640,4676145864,12121860388,(-2717000592),102863988,4205837940,528890196,13100441]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr3,fr12,fr38,fr9,fr10,fr28,fr29,fr30,fr39,fr139,fr567,fr300],[2,67398320,115402502,435110653,596406288,168382102,200,268677636,510680008,1494689711,1398983087,(-452833432),17143998,190292982,88148366,262008820,26200882]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr28,fr29,fr30,fr139,fr567,fr613],[1,33699160,57701251,822220784,350915807,84191051,100,39192327,779357644,779357644,267780709,131020410,(-226416716),8571999,44074183,393013230,13100441]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr297,fr139,fr303],[2,67398320,115402502,982565075,596406288,2797966174,168382102,200,78384654,1034697648,1296706468,1845637518,(-452833432),17143998,13100441,88148366,13100441]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr6,fr7,fr9,fr10,fr29,fr30,fr139,fr567,fr304],[6,202194960,346207506,2620184200,1527210044,6821845602,505146306,600,235153962,1532040024,3104092944,5536912554,(-1358500296),51431994,264445098,524017640,13100441]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr29,fr30,fr39,fr139,fr567,fr305],[12,404389920,692415012,80217792,2530402448,3323389988,6208185888,1010292612,1200,4676145864,12121860388,(-2717000592),102863988,4205837940,528890196,524017640,13100441]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr15,fr3,fr292,fr6,fr7,fr9,fr10,fr29,fr30,fr297,fr73,fr148],[1,33699160,57701251,196490615,429207554,612956627,84191051,393013230,39192327,779357644,779357644,398801119,(-226416716),8571999,13100441,100,44074183]⟩,⟨[fr612,fr1,fr69,fr15,fr77,fr3,fr12,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr298,fr299,fr139],[1,33699160,57701251,364349439,32000,84191051,100,153627475,306095455,167166734,1053855169,(-226416716),8571999,266903128,196490615,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr15,fr77,fr3,fr43,fr38,fr8,fr10,fr29,fr30,fr39,fr298,fr299,fr73,fr148],[1,33699160,57701251,364349439,32000,84191051,153627475,306095455,167166734,1053855169,(-226416716),8571999,266903128,196490615,13100441,100,44074183]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr29,fr30,fr39,fr139,fr300],[1,33699160,57701251,661706866,167198734,888303079,255340004,84191051,100,131004410,389678822,1446836399,(-226416716),8571999,350486495,44074183,13100441]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr8,fr10,fr29,fr30,fr39,fr139,fr301],[1,33699160,57701251,42879140,102276619,393029230,84191051,100,131004410,327519025,124319594,922818759,(-226416716),8571999,288326698,44074183,13100441]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr302,fr139,fr303],[11,370690760,634713761,2232199304,1632998907,5690837064,926101561,1100,4286467042,10404984398,794057231,(-2490583876),94291989,3855351445,39301323,484816013,104803528]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr8,fr10,fr29,fr30,fr39,fr139,fr304],[6,202194960,346207506,519283660,613659714,2620184200,505146306,600,524017640,2096118560,483908744,5536912554,(-1358500296),51431994,1860964598,264445098,13100441]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr292,fr38,fr10,fr28,fr29,fr30,fr39,fr139,fr305],[12,404389920,692415012,2006384808,3162954404,6208185888,1010292612,1200,524017640,4676145864,12041642596,80217792,(-2717000592),102863988,4205837940,528890196,13100441]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr29,fr30,fr291,fr302,fr73,fr148],[300,10109748000,17310375300,45217273505,290790431610,25257315300,280602123330,11757698100,76602001200,212598975300,155204647200,(-66672849590),2571599700,250433042,3554482737,30000,13222254900]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr38,fr10,fr28,fr29,fr30,fr39,fr306,fr139,fr303],[10,336991600,577012510,1671987340,1806100740,5173488240,841910510,1000,3896788220,9619854865,918376825,(-2264167160),85719990,3504864950,39301323,440741830,91703087]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr292,fr6,fr7,fr27,fr9,fr10,fr29,fr30,fr306,fr73,fr148],[1,33699160,57701251,285429602,602277387,84191051,917030870,39192327,255340004,435078653,517348824,136792299,(-226416716),8571999,13100441,100,44074183]⟩,⟨[fr612,fr1,fr69,fr15,fr24,fr3,fr12,fr86,fr106,fr8,fr9,fr10,fr290,fr59,fr60,fr189,fr131],[12,404389920,692415012,11964093772,3667149649,1010292612,1200,196833603,3395508923,54888208,665307932,15776904348,784718508,(-2714384688),102863988,117576981,528890196]⟩,⟨[fr612,fr1,fr69,fr15,fr24,fr3,fr12,fr106,fr9,fr10,fr290,fr28,fr59,fr60,fr291,fr189,fr131],[12,404389920,692415012,11811425384,2119924929,1010292612,1200,1875728307,2212532652,14153345434,1572052920,1623558914,(-2976829492),102863988,65611201,117576981,528890196]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr59,fr60,fr291,fr293,fr131],[12,404389920,692415012,2045656456,7366237980,1010292612,1200,12645878028,470307924,3064080048,8503959012,6208185888,(-5747465689),102863988,104803528,14217930948,528890196]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr292,fr38,fr9,fr10,fr59,fr60,fr39,fr294,fr131],[1,33699160,57701251,327527025,167198734,1398983087,84191051,100,131004410,134338818,255340004,1446836399,(-226416716),8571999,95146491,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr59,fr60,fr297,fr131],[1,33699160,57701251,196490615,429207554,612956627,84191051,100,393013230,39192327,779357644,779357644,398801119,(-226416716),8571999,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr15,fr77,fr3,fr12,fr43,fr38,fr8,fr10,fr59,fr60,fr39,fr298,fr299,fr131],[1,33699160,57701251,364349439,32000,84191051,100,153627475,306095455,167166734,1053855169,(-226416716),8571999,266903128,196490615,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr59,fr60,fr291,fr302,fr131],[300,10109748000,17310375300,45217273505,290790431610,25257315300,30000,280602123330,11757698100,76602001200,212598975300,155204647200,(-66672849590),2571599700,250433042,3554482737,13222254900]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr59,fr60,fr306,fr131],[1,33699160,57701251,285429602,602277387,84191051,100,917030870,39192327,255340004,435078653,517348824,136792299,(-226416716),8571999,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr12,fr86,fr78,fr106,fr10,fr61,fr62,fr189,fr131],[12,404389920,692415012,849240876,14197594492,2763020565,359475956,1010292612,1200,196833603,425242552,3450397131,17346341364,2714384688,102863988,117576981,528890196]⟩,⟨[fr612,fr1,fr69,fr37,fr15,fr24,fr77,fr3,fr12,fr78,fr106,fr10,fr61,fr62,fr291,fr189,fr131],[12,404389920,692415012,2555132102,18396711356,1188351741,97031152,1010292612,1200,1475021768,1875728307,18921010188,2976829492,102863988,65611201,117576981,528890196]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr61,fr62,fr291,fr293,fr131],[12,404389920,692415012,2045656456,7366237980,1010292612,1200,12645878028,470307924,3064080048,8503959012,6208185888,5747465689,102863988,104803528,14217930948,528890196]⟩,⟨[fr612,fr1,fr69,fr37,fr2,fr15,fr3,fr12,fr292,fr38,fr9,fr10,fr61,fr62,fr39,fr294,fr131],[1,33699160,57701251,327527025,167198734,1398983087,84191051,100,131004410,134338818,255340004,1446836399,226416716,8571999,95146491,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr15,fr3,fr12,fr292,fr6,fr7,fr9,fr10,fr61,fr62,fr297,fr131],[1,33699160,57701251,196490615,429207554,612956627,84191051,100,393013230,39192327,779357644,779357644,398801119,226416716,8571999,13100441,44074183]⟩,⟨[fr612,fr1,fr69,fr2,fr15,fr24,fr3,fr12,fr43,fr38,fr10,fr61,fr62,fr39,fr298,fr299,fr131],[1,33699160,57701251,167198734,364285439,16000,84191051,100,320826209,389678822,1053823169,226416716,8571999,350486495,196506615,13100441,44074183]⟩]
private theorem frk27:FQ.allOk 16 frc27=true:=by decide +kernel
@[reducible] private noncomputable def frc28:List FQ.C:=[⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr61,fr62,fr291,fr302,fr131],[300,10109748000,17310375300,45217273505,290790431610,25257315300,30000,280602123330,11757698100,76602001200,212598975300,155204647200,66672849590,2571599700,250433042,3554482737,13222254900]⟩,⟨[fr612,fr1,fr69,fr34,fr2,fr3,fr12,fr292,fr6,fr7,fr27,fr9,fr10,fr61,fr62,fr306,fr131],[1,33699160,57701251,285429602,602277387,84191051,100,917030870,39192327,255340004,435078653,517348824,136792299,226416716,8571999,13100441,44074183]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr73,fr74,fr75,fr76,fr413,fr340],[6,346207506,3467253610,5838503056,1826766184,1321619878,600,157205292,4205837940,235153962,202194960,8763373910,5173685882,51431994,5997765742,65959879,264445098]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr73,fr74,fr29,fr81,fr76,fr340],[6,346207506,3467253610,5838503056,1826766184,1321619878,600,157205292,4205837940,235153962,202194960,8763373910,5173685882,88336103,51431994,5997765742,264445098]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr81,fr76,fr112,fr185,fr340],[6,346207506,3467253610,5838503056,1826766184,1321619878,600,157205292,4205837940,235153962,5173685882,88336103,51431994,5997765742,8763373910,(-202194960),264445098]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr81,fr76,fr212,fr213,fr340],[6,346207506,3467253610,5838503056,1826766184,1321619878,600,157205292,4205837940,235153962,5173685882,88336103,51431994,5997765742,(-8695975590),67398320,264445098]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr81,fr76,fr217,fr218,fr340],[6,346207506,3467253610,5838503056,1826766184,1321619878,600,157205292,4205837940,235153962,5173685882,88336103,51431994,5997765742,8561178950,202194960,264445098]⟩,⟨[fr614,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr73,fr74,fr83,fr84,fr85,fr14,fr340],[6,3467253610,11836268798,1826766184,1321619878,600,157205292,4205837940,235153962,202194960,2765608168,5173685882,5997765742,65959879,51431994,346207506,264445098]⟩,⟨[fr614,fr1,fr37,fr2,fr24,fr3,fr4,fr13,fr5,fr6,fr106,fr74,fr91,fr107,fr329,fr104,fr482],[3,101097480,1733626805,4749097933,1829846405,825046989,572473836,300,78602646,117576981,1169036466,2586842941,88336103,1717176267,173103753,25715997,132222549]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr130,fr131,fr317,fr134,fr135],[6,202194960,346207506,9465019352,11836268798,1826766184,1321619878,600,157205292,235153962,5173685882,3434352534,88336103,51431994,264445098,5997765742,4676145864]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr71,fr107,fr130,fr131,fr317,fr163,fr136,fr576],[6,202194960,346207506,8640939492,6662582916,1826766184,1321619878,600,157205292,5173685882,3434352534,88336103,51431994,264445098,497540018,235153962,5997765742]⟩,⟨[fr614,fr1,fr92,fr2,fr3,fr4,fr13,fr5,fr6,fr107,fr147,fr148,fr349,fr149,fr135,fr150,fr151],[6,202194960,346207506,6662582916,1826766184,1321619878,600,157205292,235153962,3434352534,88336103,51431994,264445098,14638705234,4676145864,8640939492,5173685882]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr3,fr13,fr5,fr6,fr74,fr107,fr147,fr148,fr349,fr135,fr159,fr160],[1,33699160,57701251,1136963266,3514601324,84191051,100,26200882,39192327,1743360899,572392089,(-95412306),8571999,44074183,779357644,1440167583,660809939]⟩,⟨[fr614,fr1,fr92,fr37,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr147,fr148,fr349,fr135,fr161],[4,134796640,230805004,4204582530,6103940866,3217099370,2880335166,400,104803528,156769308,1556043798,2289568356,1058518359,34287996,176296732,3117430576,5997765742]⟩]
private theorem frk28:FQ.allOk 16 frc28=true:=by decide +kernel
@[reducible] private noncomputable def frc29:List FQ.C:=[⟨[fr68,fr1,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr13,fr92,fr93,fr94,fr95],[30,13457250,415993800,152355882,63482524,97291388,71244330,59981400,7568400,55109190,70449640,175398696,64151736,16146720,10658790,41935257,7057950,41935257]⟩,⟨[fr68,fr1,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr98,fr99,fr14,fr100,fr95],[30,13457250,415993800,152355882,63482524,97291388,71244330,59981400,7568400,55109190,70449640,175398696,64151736,41935257,16146720,10658790,7057950,41935257]⟩,⟨[fr68,fr1,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr102,fr99,fr103,fr104,fr95],[30,13457250,415993800,152355882,63482524,97291388,71244330,59981400,7568400,55109190,70449640,175398696,64151736,41935257,16146720,10658790,7057950,41935257]⟩,⟨[fr68,fr37,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr91,fr92,fr110,fr111,fr112,fr113,fr95],[30,415993800,152355882,63482524,97291388,71244330,59981400,7568400,55109190,70449640,13457250,64151736,6044103,16146720,4614687,188855946,7057950,41935257]⟩,⟨[fr220,fr1,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr13,fr92,fr93,fr94,fr95],[60,25915560,399757140,304569264,127014488,194580136,142707720,120092880,15137100,110113680,140868740,352290732,128198652,31642980,21702720,83862219,14103300,83862219]⟩,⟨[fr220,fr1,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr98,fr99,fr14,fr100,fr95],[60,25915560,399757140,304569264,127014488,194580136,142707720,120092880,15137100,110113680,140868740,352290732,128198652,83862219,31642980,21702720,14103300,83862219]⟩,⟨[fr220,fr1,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr102,fr99,fr103,fr104,fr95],[60,25915560,399757140,304569264,127014488,194580136,142707720,120092880,15137100,110113680,140868740,352290732,128198652,83862219,31642980,21702720,14103300,83862219]⟩,⟨[fr220,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr91,fr92,fr110,fr111,fr112,fr113,fr95],[60,399757140,304569264,127014488,194580136,142707720,120092880,15137100,110113680,140868740,25915560,128198652,11793381,31642980,9909339,378206292,14103300,83862219]⟩,⟨[fr275,fr1,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr13,fr92,fr93,fr94,fr95],[15,6372690,207975420,76330077,31688504,48648523,35555115,30018645,3783855,27666420,35257445,88210161,32020956,7909065,5444865,20976492,3514635,20976492]⟩,⟨[fr275,fr1,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr98,fr99,fr14,fr100,fr95],[15,6372690,207975420,76330077,31688504,48648523,35555115,30018645,3783855,27666420,35257445,88210161,32020956,20976492,7909065,5444865,3514635,20976492]⟩,⟨[fr275,fr1,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr73,fr91,fr102,fr99,fr103,fr104,fr95],[15,6372690,207975420,76330077,31688504,48648523,35555115,30018645,3783855,27666420,35257445,88210161,32020956,20976492,7909065,5444865,3514635,20976492]⟩,⟨[fr275,fr34,fr2,fr15,fr77,fr3,fr4,fr5,fr6,fr78,fr72,fr91,fr92,fr110,fr111,fr112,fr113,fr95],[15,207975420,76330077,31688504,48648523,35555115,30018645,3783855,27666420,35257445,6372690,32020956,2921343,7909065,2523522,94582851,3514635,20976492]⟩,⟨[fr275,fr34,fr2,fr15,fr3,fr5,fr38,fr78,fr286,fr287,fr129,fr125,fr212,fr213,fr139,fr215,fr13,fr92],[15,145935819,14290476,13244224,129615672,3783855,27666420,16813165,5053202,5053202,62039601,(-83905968),(-92458621),2124230,3514635,16010478,7909065,5444865]⟩,⟨[fr288,fr1,fr69,fr70,fr34,fr15,fr289,fr12,fr6,fr295,fr7,fr296,fr27,fr9,fr10,fr29,fr89,fr297],[2,30000000040,2341066,105072238,315391090,1231940768,33987642,30000000000,334443672,751031340,1198625934,751031340,60124370,1198625934,1052718382,(-423332563),50266984,25034378]⟩,⟨[fr288,fr1,fr69,fr70,fr37,fr15,fr24,fr289,fr12,fr292,fr295,fr38,fr296,fr10,fr29,fr89,fr39,fr300],[2,30000000040,2341066,105072238,1555155856,2279377450,197250814,33987642,30000000000,60124370,190219410,599312967,190219410,3055468622,(-423332563),50266984,264869295,25034378]⟩,⟨[fr308,fr92,fr309,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr79,fr310,fr313],[5,5852665,262680595,6880079415,2492063798,1282549996,1575786927,2067749804,2152718909,75000000000,125171890,836109180,998854945,75000000100,78206824284,266885117,125667460,2574641872]⟩,⟨[fr308,fr92,fr309,fr2,fr289,fr13,fr316,fr38,fr71,fr312,fr72,fr73,fr74,fr83,fr221,fr87,fr88,fr317],[2,2341066,105072238,4895240288,33987642,30000000000,50068756,334443672,379532322,50068756,30000000040,30122196492,2901271156,899180276,99170634,2154231014,273126295,50266984]⟩,⟨[fr308,fr92,fr309,fr2,fr289,fr13,fr316,fr38,fr71,fr312,fr72,fr73,fr74,fr83,fr221,fr87,fr90,fr314],[2,2341066,105072238,4895240288,33987642,30000000000,50068756,334443672,379532322,50068756,30000000040,30122196492,2901271156,899180276,99170634,2154231014,273126295,50266984]⟩,⟨[fr308,fr1,fr37,fr2,fr289,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr91,fr14,fr318,fr93,fr320,fr322],[3,45000000060,3033159067,1509288649,50981463,45000000000,75103134,501665508,794607885,3983808008,1094888582,(-1037932698),776702971,3511599,157608357,1287320936,75400476,1287320936]⟩,⟨[fr308,fr1,fr37,fr2,fr289,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr91,fr98,fr324,fr42,fr325,fr322],[3,45000000060,3033159067,1509288649,50981463,45000000000,75103134,501665508,794607885,3983808008,1094888582,(-1037932698),776702971,1287320936,3511599,157608357,75400476,1287320936]⟩,⟨[fr308,fr1,fr37,fr2,fr289,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr91,fr102,fr324,fr327,fr328,fr322],[3,45000000060,3033159067,1509288649,50981463,45000000000,75103134,501665508,794607885,3983808008,1094888582,(-1037932698),776702971,1287320936,3511599,157608357,75400476,1287320936]⟩,⟨[fr308,fr37,fr2,fr24,fr3,fr4,fr13,fr5,fr38,fr106,fr72,fr74,fr91,fr334,fr335,fr112,fr336,fr322],[6,4477102364,7515146317,2805390323,935969772,1037932698,90000000000,150206268,1003331016,794607885,90000000120,3778992934,515473244,7023198,315216714,90767619720,150800952,774642768]⟩,⟨[fr308,fr1,fr309,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr74,fr124,fr337,fr59,fr14,fr338],[6,90000000120,315216714,24790584434,3765372955,6230157050,6332119976,90000000000,150206268,1003331016,1198625934,7597046306,8256095298,9372143213,(-4963998889),2647093639,7023198,150800952]⟩,⟨[fr308,fr1,fr92,fr309,fr2,fr15,fr3,fr13,fr5,fr38,fr312,fr73,fr339,fr337,fr130,fr340,fr132,fr133],[2,30000000040,2341066,105072238,120117266,305678240,1695997830,30000000000,50068756,334443672,176579530,1306160708,864992736,(-1041572266),259507585,50266984,3617024502,3597498640]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr337,fr130,fr340,fr136,fr341],[5,75000000100,5852665,262680595,6880079415,2492063798,283695051,2067749804,2152718909,75000000000,125171890,2996564835,3206824184,(-2574641872),643887497,125667460,836109180,2574641872]⟩,⟨[fr308,fr1,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr74,fr337,fr138,fr14,fr318,fr342,fr343],[6,90000000120,24790584434,13137516168,6230157050,6332119976,90000000000,150206268,1003331016,1198625934,26341332732,8256095298,(-14336142102),2647093639,7023198,315216714,150800952,18744286426]⟩,⟨[fr308,fr1,fr37,fr2,fr289,fr13,fr5,fr6,fr7,fr312,fr337,fr107,fr138,fr14,fr318,fr342,fr344,fr345],[2,30000000040,2752031766,3546100568,33987642,30000000000,50068756,334443672,8793990768,3330872234,1553405942,3883795708,(-172988783),2341066,105072238,50266984,4305437818,4884278176]⟩,⟨[fr308,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr73,fr74,fr337,fr138,fr14,fr318,fr342,fr135,fr347,fr348],[16,240000000320,47183917000,885779800,1157680936,240000000000,400550048,2675549376,4530817816,22016254128,(-5373344204),2776817437,18728528,840577904,402135872,9589007472,5373344204,14327548932]⟩,⟨[fr308,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr337,fr138,fr14,fr318,fr342,fr136,fr341],[5,75000000100,6880079415,2492063798,283695051,2067749804,2152718909,75000000000,125171890,2996564835,3206824184,(-2574641872),643887497,5852665,262680595,125667460,836109180,2574641872]⟩,⟨[fr308,fr1,fr92,fr2,fr3,fr13,fr5,fr6,fr73,fr339,fr337,fr147,fr42,fr349,fr149,fr135,fr150,fr151],[4,60000000080,4682132,946552652,3038836600,60000000000,100137512,668887344,1552844236,1553405942,(-1553405942),430725405,210144476,100533968,7901315400,2397251868,7057469474,448120700]⟩,⟨[fr308,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr74,fr337,fr147,fr42,fr349,fr136,fr341,fr162],[24,360000000480,28092792,94367834000,24920628200,25328479904,360000000000,600825072,14383511208,30388185224,33024381192,(-19855995556),1216231343,1260866856,603203808,4013324064,19855995556,37488572852]⟩,⟨[fr308,fr1,fr92,fr37,fr2,fr289,fr13,fr5,fr71,fr73,fr337,fr147,fr42,fr349,fr163,fr136,fr341,fr164],[8,120000000160,9364264,11008127064,14184402272,135950568,120000000000,200275024,13323488936,1686568440,(-2397251868),1460763777,420288952,201067936,8528985200,1337774688,2397251868,8610875636]⟩]
private theorem frk29:FQ.allOk 17 frc29=true:=by decide +kernel
@[reducible] private noncomputable def frc30:List FQ.C:=[⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr289,fr13,fr312,fr74,fr350,fr337,fr166,fr107,fr90,fr351,fr352,fr353],[42,630000000840,49162386,2206516998,47679725296,65461242564,713740482,630000000000,4885568618,45520473824,30150312654,90822588724,4885568618,77360587136,14147203203,1055606664,201252972,850190904]⟩,⟨[fr308,fr1,fr92,fr309,fr15,fr16,fr311,fr289,fr13,fr38,fr337,fr166,fr107,fr90,fr351,fr39,fr354,fr170],[2,30000000040,2341066,105072238,7605878914,191624876,381844286,33987642,30000000000,599312967,(-131500506),2686281568,513982812,423332563,50266984,264869295,25034378,2752031766]⟩,⟨[fr308,fr1,fr92,fr309,fr289,fr13,fr38,fr74,fr337,fr107,fr90,fr351,fr39,fr355,fr354,fr172,fr356,fr151],[62,930000001240,72573046,3257239378,1053616902,930000000000,18578701977,47502806020,117787270451,259661039446,42846443613,1558276504,8210948145,80303479111,3748379134,42493300385,5944626832,55754233234]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr289,fr13,fr38,fr74,fr337,fr107,fr90,fr351,fr39,fr355,fr172,fr364],[2,30000000040,2341066,105072238,619785466,6876972802,33987642,30000000000,599312967,3330872234,776702971,2330389766,172988783,50266984,264869295,776702971,1975328905,50068756]⟩,⟨[fr308,fr1,fr92,fr309,fr2,fr311,fr289,fr13,fr38,fr350,fr337,fr107,fr90,fr351,fr39,fr173,fr365,fr151],[2,30000000040,2341066,105072238,2015240169,98625407,33987642,30000000000,599312967,1134812603,3055468622,2348670656,423332563,50266984,264869295,961823083,25034378,4793382877]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr289,fr13,fr38,fr74,fr350,fr337,fr107,fr90,fr351,fr39,fr366,fr367],[6,90000000120,7023198,315216714,12068608708,367393968,101962926,90000000000,1797938901,9992616702,5703064270,15766409028,11051512448,2021029029,150800952,794607885,2093815122,150206268]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr289,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr107,fr314,fr183,fr352],[6,90000000120,7023198,315216714,5929709872,3616191252,101962926,90000000000,94465656,1012823894,5684222480,2984668338,8314349836,823892582,7020977792,150800952,1265303781,55740612]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr15,fr289,fr13,fr38,fr337,fr166,fr107,fr314,fr183,fr39,fr355,fr354],[2,30000000040,2341066,105072238,2216532130,1261218682,1602879806,33987642,30000000000,599312967,785843416,1233438010,2348670656,50266984,423332563,264869295,535499636,25034378]⟩,⟨[fr308,fr1,fr92,fr309,fr2,fr289,fr13,fr38,fr74,fr337,fr166,fr182,fr107,fr314,fr183,fr39,fr173,fr365],[2,30000000040,2341066,105072238,2522897828,33987642,30000000000,599312967,1424347570,(-250343780),715344412,518093598,2348670656,50266984,423332563,264869295,454165424,25034378]⟩,⟨[fr308,fr1,fr92,fr309,fr37,fr2,fr289,fr13,fr38,fr74,fr350,fr337,fr107,fr314,fr183,fr39,fr366,fr367],[6,90000000120,7023198,315216714,12068608708,367393968,101962926,90000000000,1797938901,9992616702,5703064270,15766409028,11051512448,150800952,2021029029,794607885,2093815122,150206268]⟩,⟨[fr308,fr92,fr309,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr312,fr337,fr166,fr184,fr185,fr342],[6,7023198,315216714,8256095298,5050916548,5490444298,935969772,1037932698,90000000000,150206268,749087499,254243517,1029130256,(-1029130256),2575549988,(-89727309160),(-90000000120),150800952]⟩,⟨[fr308,fr92,fr309,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr312,fr337,fr166,fr212,fr213,fr342],[6,7023198,315216714,8256095298,5050916548,5490444298,935969772,1037932698,90000000000,150206268,749087499,254243517,1029130256,(-1029130256),2575549988,(-59727309120),30000000040,150800952]⟩,⟨[fr308,fr92,fr309,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr38,fr312,fr72,fr337,fr166,fr218,fr342],[6,7023198,315216714,8256095298,5050916548,5490444298,935969772,1037932698,90000000000,150206268,749087499,254243517,1029130256,272690960,(-1029130256),2575549988,89727309160,150800952]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr15,fr16,fr24,fr289,fr12,fr316,fr312,fr9,fr10,fr29,fr89,fr352,fr317],[18,7134122934,849247956,87768288,12344364503,44786976317,2724316679,4836167641,2114814744,62489216754,78036671,1908933976,3083307007,31768212504,(-5999024837),173967066,366179461,615992634]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr15,fr16,fr24,fr289,fr316,fr312,fr9,fr10,fr29,fr89,fr352,fr73,fr340],[18,7134122934,849247956,87768288,12344364503,44786976317,2724316679,4836167641,2114814744,78036671,1908933976,3083307007,31768212504,(-5999024837),173967066,366179461,62489216754,615992634]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr38,fr58,fr27,fr9,fr29,fr89,fr375,fr317],[6,2378040978,283082652,29256096,512554512,2324691970,704938248,20829738918,5915109144,347450538,665049876,49357348,5402512512,2223629304,(-2699403061),57989022,5915109144,205330878]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr374,fr6,fr38,fr58,fr27,fr9,fr29,fr89,fr375,fr73,fr340],[6,2378040978,283082652,29256096,512554512,2324691970,704938248,5915109144,347450538,665049876,49357348,5402512512,2223629304,(-2699403061),57989022,5915109144,20829738918,205330878]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr2,fr15,fr289,fr12,fr374,fr6,fr38,fr9,fr10,fr29,fr89,fr376,fr317],[2,792680326,94360884,9752032,616980890,734471898,2636142072,234979416,6943246306,246786740,609390326,122968596,741209768,2465276528,(-489137505),19329674,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr2,fr15,fr289,fr374,fr6,fr38,fr9,fr10,fr29,fr89,fr376,fr73,fr340],[2,792680326,94360884,9752032,616980890,734471898,2636142072,234979416,246786740,609390326,122968596,741209768,2465276528,(-489137505),19329674,24678674,6943246306,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr15,fr289,fr12,fr374,fr6,fr7,fr9,fr10,fr29,fr89,fr377,fr317],[2,792680326,94360884,9752032,370166070,1228045378,1155421632,234979416,6943246306,740360220,732358922,1728356728,1728356728,490982608,(-489137505),19329674,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr15,fr289,fr374,fr6,fr7,fr9,fr10,fr29,fr89,fr377,fr73,fr340],[2,792680326,94360884,9752032,370166070,1228045378,1155421632,234979416,740360220,732358922,1728356728,1728356728,490982608,(-489137505),19329674,24678674,6943246306,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr15,fr311,fr289,fr12,fr6,fr43,fr38,fr8,fr10,fr29,fr89,fr378,fr379,fr317],[2,792680326,94360884,9752032,166631736,28080,234979416,6943246306,235402467,130117200,496956455,734443818,1724944388,(-489137505),19329674,370166070,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr15,fr311,fr289,fr6,fr43,fr38,fr8,fr10,fr29,fr89,fr378,fr379,fr73,fr340],[2,792680326,94360884,9752032,166631736,28080,234979416,235402467,130117200,496956455,734443818,1724944388,(-489137505),19329674,370166070,24678674,6943246306,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr2,fr289,fr12,fr374,fr6,fr7,fr8,fr9,fr29,fr89,fr380,fr317,fr381,fr382],[118,46768139234,5567292156,575369888,48582173510,13863785544,409651532054,16535469740,43209176398,149514741192,57775622784,96856082680,(-25157339775),1140450766,345509860,4038173934,740354604,81779493832]⟩,⟨[fr368,fr1,fr69,fr70,fr289,fr12,fr374,fr38,fr27,fr29,fr89,fr39,fr380,fr317,fr383,fr264,fr151,fr384],[174,68963188362,8209396908,848426784,20443209192,604062428622,312105102776,75183517668,211760519102,(-69607865375),1681681638,11468291454,4852334882,5954595462,205483713264,5410580488,73882843378,76081687784]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr38,fr29,fr89,fr39,fr380,fr317,fr381,fr151,fr385],[150,59451024450,7077066300,731402400,194833110890,16126328130,17623456200,520743472950,160885322040,64813377300,(-35444901995),1449725550,9886458150,1478777286,5133271950,248082176,246244278000,46304371800]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr7,fr27,fr9,fr29,fr89,fr380,fr317,fr271],[2,792680326,94360884,9752032,541031614,1298784830,234979416,6943246306,1974293920,732358922,741209768,813690544,1234783248,(-613178593),19329674,24678674,68443626,496164352]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr374,fr6,fr7,fr58,fr27,fr9,fr29,fr89,fr380,fr73,fr340],[150,59451024450,7077066300,731402400,34995522090,119240093738,17623456200,118302182880,48972946926,37728815928,248082176,75911721360,85166278320,(-35444901995),1449725550,1478777286,520743472950,5133271950]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr29,fr89,fr387,fr317],[20,7926803260,943608840,97520320,5405458255,15471476838,2349794160,69432463060,17252401670,7318407476,7396552448,215906,8149859800,12341355300,(-4890295520),193296740,246462881,684436260]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr374,fr6,fr7,fr58,fr27,fr9,fr29,fr89,fr387,fr73,fr340],[20,7926803260,943608840,97520320,5405458255,15471476838,2349794160,17252401670,7318407476,7396552448,215906,8149859800,12341355300,(-4890295520),193296740,246462881,69432463060,684436260]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr15,fr16,fr24,fr289,fr12,fr316,fr312,fr9,fr10,fr59,fr181,fr352,fr340],[18,7134122934,849247956,87768288,12344364503,44786976317,2724316679,4836167641,2114814744,62489216754,78036671,1908933976,3083307007,31768212504,(-5999024837),173967066,366179461,615992634]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr38,fr58,fr27,fr9,fr59,fr181,fr375,fr340],[6,2378040978,283082652,29256096,512554512,2324691970,704938248,20829738918,5915109144,347450538,665049876,49357348,5402512512,2223629304,(-2699403061),57989022,5915109144,205330878]⟩]
private theorem frk30:FQ.allOk 17 frc30=true:=by decide +kernel
@[reducible] private noncomputable def frc31:List FQ.C:=[⟨[fr368,fr1,fr69,fr70,fr37,fr2,fr15,fr289,fr12,fr374,fr6,fr38,fr9,fr10,fr59,fr181,fr376,fr340],[2,792680326,94360884,9752032,616980890,734471898,2636142072,234979416,6943246306,246786740,609390326,122968596,741209768,2465276528,(-489137505),19329674,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr15,fr289,fr12,fr374,fr6,fr7,fr9,fr10,fr59,fr181,fr377,fr340],[2,792680326,94360884,9752032,370166070,1228045378,1155421632,234979416,6943246306,740360220,732358922,1728356728,1728356728,490982608,(-489137505),19329674,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr15,fr311,fr289,fr12,fr6,fr43,fr38,fr8,fr10,fr59,fr181,fr378,fr379,fr340],[2,792680326,94360884,9752032,166631736,28080,234979416,6943246306,235402467,130117200,496956455,734443818,1724944388,(-489137505),19329674,370166070,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr59,fr181,fr380,fr340],[150,59451024450,7077066300,731402400,34995522090,119240093738,17623456200,520743472950,118302182880,48972946926,37728815928,248082176,75911721360,85166278320,(-35444901995),1449725550,1478777286,5133271950]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr59,fr181,fr387,fr340],[20,7926803260,943608840,97520320,5405458255,15471476838,2349794160,69432463060,17252401670,7318407476,7396552448,215906,8149859800,12341355300,(-4890295520),193296740,246462881,684436260]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr15,fr16,fr24,fr289,fr12,fr316,fr312,fr9,fr10,fr61,fr81,fr352,fr340],[18,7134122934,849247956,87768288,12344364503,44786976317,2724316679,4836167641,2114814744,62489216754,78036671,1908933976,3083307007,31768212504,5999024837,173967066,366179461,615992634]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr38,fr58,fr27,fr9,fr61,fr81,fr375,fr340],[6,2378040978,283082652,29256096,512554512,2324691970,704938248,20829738918,5915109144,347450538,665049876,49357348,5402512512,2223629304,2699403061,57989022,5915109144,205330878]⟩,⟨[fr368,fr1,fr69,fr70,fr37,fr2,fr15,fr289,fr12,fr374,fr6,fr38,fr9,fr10,fr61,fr81,fr376,fr340],[2,792680326,94360884,9752032,616980890,734471898,2636142072,234979416,6943246306,246786740,609390326,122968596,741209768,2465276528,489137505,19329674,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr15,fr289,fr12,fr374,fr6,fr7,fr9,fr10,fr61,fr81,fr377,fr340],[2,792680326,94360884,9752032,370166070,1228045378,1155421632,234979416,6943246306,740360220,732358922,1728356728,1728356728,490982608,489137505,19329674,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr15,fr311,fr289,fr12,fr6,fr43,fr38,fr8,fr10,fr61,fr81,fr378,fr379,fr340],[2,792680326,94360884,9752032,166631736,28080,234979416,6943246306,235402467,130117200,496956455,734443818,1724944388,489137505,19329674,370166070,24678674,68443626]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr61,fr81,fr380,fr340],[150,59451024450,7077066300,731402400,34995522090,119240093738,17623456200,520743472950,118302182880,48972946926,37728815928,248082176,75911721360,85166278320,35444901995,1449725550,1478777286,5133271950]⟩,⟨[fr368,fr1,fr69,fr70,fr34,fr2,fr289,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr61,fr81,fr387,fr340],[20,7926803260,943608840,97520320,5405458255,15471476838,2349794160,69432463060,17252401670,7318407476,7396552448,215906,8149859800,12341355300,4890295520,193296740,246462881,684436260]⟩,⟨[fr368,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr316,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378],[3,1189020489,141541326,3995312142,1009960839,411274334,763743458,10414869459,1098538383,74036022,1368884252,28994511,14628048,102665439,1869911728,2592535092,6342376990,3208206506]⟩,⟨[fr368,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378,fr377],[3,1189020489,141541326,3884258109,2194537191,263202290,615671414,10414869459,1098538383,1368884252,28994511,14628048,102665439,2462199904,2592535092,7526953342,3208206506,37018011]⟩,⟨[fr368,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378,fr380],[2,792680326,94360884,2589505406,1216238054,257730440,492709856,6943246306,732358922,1056548433,19329674,9752032,68443626,1312417616,1728356728,5429280128,1727493104,24678674]⟩,⟨[fr368,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378,fr387],[3,1189020489,141541326,3884258109,1454176971,509989030,862458154,10414869459,1098538383,1615670992,28994511,14628048,102665439,1475052944,2592535092,8020526822,2714633026,37018011]⟩,⟨[fr368,fr1,fr69,fr34,fr2,fr289,fr12,fr5,fr63,fr66,fr307,fr92,fr317,fr396,fr151,fr163,fr341,fr352],[18,7134122934,849247956,14353570347,631260174,2114814744,62489216754,78036671,30831772452,1343090420,173967066,87768288,615992634,8231621332,29549313360,18938356510,1830897305,366179461]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr310,fr76,fr413,fr414],[6,283082652,29256096,3018066512,7189951370,279617840,984556088,20829738918,148072044,2197076766,790916652,2378040978,9895378288,5120630116,57989022,6169626272,408741317,205330878]⟩,⟨[fr408,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr29,fr314,fr76,fr42,fr414],[6,283082652,3018066512,7189951370,279617840,984556088,20829738918,148072044,2197076766,790916652,2378040978,9895378288,5120630116,(-234774251),57989022,6169626272,29256096,205330878]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr314,fr76,fr112,fr185,fr414],[6,283082652,29256096,2227149860,7980868022,279617840,984556088,20829738918,148072044,790916652,2197076766,5911546768,(-234774251),57989022,6169626272,9895378288,(-2378040978),205330878]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr29,fr314,fr76,fr212,fr213,fr414],[6,283082652,29256096,2227149860,7980868022,279617840,984556088,20829738918,148072044,790916652,2197076766,5911546768,(-234774251),57989022,6169626272,(-9102697962),792680326,205330878]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr74,fr29,fr314,fr76,fr217,fr218,fr414],[6,283082652,29256096,3018066512,7189951370,279617840,984556088,20829738918,148072044,2197076766,790916652,5120630116,(-234774251),57989022,6169626272,7517337310,2378040978,205330878]⟩,⟨[fr408,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr29,fr314,fr42,fr414,fr421,fr107,fr135,fr422],[8,3170721304,377443536,86353269596,15404337404,16344255068,27772985224,197429392,2929435688,34109277484,(-4070910739),77318696,39008128,273774504,23257681980,6429220312,6913426912,45094540852]⟩,⟨[fr408,fr1,fr92,fr37,fr2,fr289,fr13,fr5,fr6,fr74,fr29,fr314,fr42,fr414,fr421,fr107,fr135,fr423],[2,792680326,94360884,1157998564,6779149554,234979416,6943246306,49357348,732358922,3283257040,3788257,19329674,9752032,68443626,1728356728,1607305078,1728356728,984556088]⟩,⟨[fr408,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr74,fr83,fr84,fr315,fr14,fr414],[6,29256096,3018066512,13359577642,279617840,984556088,20829738918,148072044,2197076766,790916652,2378040978,3725752016,5120630116,6169626272,408741317,57989022,283082652,205330878]⟩,⟨[fr408,fr1,fr37,fr15,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr91,fr107,fr324,fr327,fr328,fr432,fr448],[1,396340163,1187200791,1240532943,124861057,242350765,3471623153,24678674,131819442,366179461,169248647,435877439,803652539,47180442,4876016,9664837,34221813,1542406568]⟩,⟨[fr408,fr1,fr37,fr2,fr24,fr4,fr13,fr5,fr6,fr38,fr63,fr74,fr277,fr107,fr329,fr330,fr328,fr433],[1,396340163,184779750,2544827609,981668072,117489708,3471623153,24678674,3994739,362184722,139808920,1171669688,(-109913194),803652539,47180442,4876016,9664837,34221813]⟩,⟨[fr408,fr1,fr92,fr37,fr2,fr289,fr13,fr5,fr6,fr74,fr107,fr147,fr42,fr349,fr430,fr135,fr159,fr160],[2,792680326,94360884,2142554652,6779149554,234979416,6943246306,49357348,732358922,3283257040,1607305078,(-242350765),9752032,19329674,68443626,1728356728,2712912816,984556088]⟩,⟨[fr408,fr1,fr92,fr37,fr15,fr3,fr4,fr13,fr5,fr6,fr74,fr107,fr147,fr42,fr349,fr430,fr135,fr161],[2,792680326,94360884,2374401582,2481065886,1121476992,1356456408,6943246306,49357348,732358922,338497294,1607305078,435877439,9752032,19329674,68443626,1728356728,3084813136]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr72,fr73,fr79,fr75,fr313,fr481],[4,206598124,4436028916,2193674124,2090189212,1675269124,1626311304,40000,100551648,853930512,3900546820,2274235516,122595464,2529177184,161981057,38604192,2274235516,161348512]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr79,fr75,fr313,fr340],[12,619794372,13308086748,6581022372,2370020816,3900546820,5025807372,4878933912,120000,301654944,2561791536,2922159728,367786392,7587531552,969988707,115812576,6822706548,484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr29,fr81,fr313,fr340],[12,619794372,13308086748,6581022372,2370020816,3900546820,5025807372,4878933912,120000,301654944,2561791536,2922159728,367786392,7587531552,1317426435,115812576,6822706548,484045536]⟩]
private theorem frk31:FQ.allOk 17 frc31=true:=by decide +kernel
@[reducible] private noncomputable def frc32:List FQ.C:=[⟨[fr480,fr92,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr112,fr185,fr340],[12,619794372,13308086748,6581022372,2370020816,3900546820,5025807372,4878933912,120000,301654944,2561791536,2922159728,1317426435,115812576,6822706548,7587531552,(-367786392),484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr212,fr213,fr340],[12,619794372,13308086748,6581022372,2370020816,3900546820,5025807372,4878933912,120000,301654944,2561791536,2922159728,1317426435,115812576,6822706548,(-7464936088),122595464,484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr217,fr218,fr340],[12,619794372,13308086748,6581022372,2370020816,3900546820,5025807372,4878933912,120000,301654944,2561791536,2922159728,1317426435,115812576,6822706548,7219745160,367786392,484045536]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr13,fr6,fr316,fr7,fr71,fr312,fr72,fr83,fr221,fr87,fr85,fr61,fr340],[4,206598124,3834817980,3955506948,48957820,40000,853930512,100551648,3968235088,6588739872,100551648,122595464,2019293848,500659288,3811318172,38604192,690929379,161348512]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr13,fr6,fr316,fr7,fr71,fr312,fr72,fr83,fr221,fr87,fr88,fr89,fr340],[4,206598124,3834817980,3955506948,48957820,40000,853930512,100551648,3968235088,6588739872,100551648,122595464,2019293848,500659288,3811318172,575116803,38604192,161348512]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr13,fr6,fr316,fr7,fr71,fr312,fr72,fr83,fr221,fr87,fr90,fr81,fr340],[4,206598124,3834817980,3955506948,48957820,40000,853930512,100551648,3968235088,6588739872,100551648,122595464,2019293848,500659288,3811318172,575116803,38604192,161348512]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr91,fr14,fr93,fr94,fr322,fr317],[6,183893196,6654043374,1016275670,1195477251,1122040521,60000,150827472,3003092432,1280895768,4824540488,8158343612,180308677,309897186,2842794395,57906288,2842794395,242022768]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr91,fr14,fr94,fr322,fr93,fr317],[6,183893196,6654043374,1016275670,1195477251,1122040521,60000,150827472,3003092432,1280895768,4824540488,8158343612,180308677,309897186,57906288,2842794395,2842794395,242022768]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr91,fr98,fr324,fr100,fr322,fr349],[6,183893196,6654043374,1016275670,1195477251,1122040521,60000,150827472,3003092432,1280895768,4824540488,8158343612,180308677,2842794395,309897186,57906288,2842794395,242022768]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr91,fr324,fr100,fr322,fr98,fr349],[6,183893196,6654043374,1016275670,1195477251,1122040521,60000,150827472,3003092432,1280895768,4824540488,8158343612,180308677,309897186,57906288,2842794395,2842794395,242022768]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr91,fr107,fr324,fr104,fr322,fr483,fr349],[6,183893196,6654043374,1016275670,1195477251,1122040521,60000,150827472,3003092432,1280895768,4824540488,180308677,3212833968,309897186,57906288,2842794395,2842794395,242022768]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr91,fr107,fr329,fr104,fr322,fr482,fr223,fr135,fr483],[6,183893196,6654043374,1016275670,1195477251,1122040521,60000,150827472,1280895768,180308677,3212833968,309897186,57906288,2842794395,242022768,4824540488,4383239592,2842794395]⟩,⟨[fr480,fr1,fr34,fr15,fr3,fr13,fr5,fr6,fr38,fr312,fr73,fr339,fr124,fr337,fr59,fr14,fr126,fr340],[16,490381856,10671507628,3841281502,14341047352,160000,402206592,1033425749,2382296299,2308015438,10193689700,7072608036,1418407050,(-9380623474),2040249990,826392496,154416768,645394048]⟩,⟨[fr480,fr1,fr92,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr312,fr73,fr339,fr337,fr130,fr131,fr317],[4,122595464,206598124,2809717612,567362820,463877908,3301580428,40000,100551648,364736966,489193546,647924212,2406581720,1626311304,(-2274235516),439142145,38604192,161348512]⟩,⟨[fr480,fr1,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr312,fr73,fr339,fr337,fr138,fr14,fr139,fr492],[4,122595464,2809717612,567362820,463877908,3301580428,40000,100551648,364736966,489193546,647924212,2406581720,1626311304,(-2274235516),439142145,206598124,38604192,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr57,fr73,fr337,fr147,fr148,fr349,fr151,fr136,fr341],[4,122595464,206598124,4436028916,2193674124,1675269124,1626311304,40000,100551648,2922159728,2406581720,(-2274235516),439142145,38604192,161348512,184046304,853930512,2274235516]⟩,⟨[fr480,fr1,fr92,fr2,fr3,fr13,fr6,fr316,fr74,fr337,fr107,fr147,fr148,fr349,fr223,fr493,fr135,fr159],[4,122595464,206598124,9762619160,48957820,40000,853930512,100551648,5807112212,3811318172,9764525656,(-575116803),38604192,161348512,882179308,3710766524,2922159728,10142589480]⟩,⟨[fr480,fr1,fr34,fr16,fr3,fr13,fr316,fr71,fr312,fr350,fr337,fr166,fr107,fr167,fr14,fr89,fr352,fr342],[12,367786392,7148332144,2948153696,146873460,120000,159333192,1846685088,1832192192,5288812652,14905187716,3360210896,15080792760,(-2863924425),619794372,115812576,142321752,484045536]⟩]
private theorem frk32:FQ.allOk 17 frc32=true:=by decide +kernel
@[reducible] private noncomputable def frc33:List FQ.C:=[⟨[fr480,fr1,fr15,fr16,fr3,fr13,fr38,fr337,fr107,fr167,fr14,fr89,fr39,fr355,fr494,fr354,fr342,fr227],[60,1838931960,602038204716,610318053056,734367300,600000,21916197960,336373407420,704875154520,(-132345470385),3098971860,579062880,9107240280,117578615180,92059524460,12673526778,2420227680,23838778836]⟩,⟨[fr480,fr1,fr311,fr3,fr13,fr38,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr494,fr354,fr342,fr151,fr46],[4,122595464,1873520736,48957820,40000,1461079864,775232468,2785333132,4611625704,(-876771747),206598124,38604192,607149352,1830398224,50275824,161348512,4858893296,1025470424]⟩,⟨[fr480,fr1,fr34,fr311,fr3,fr13,fr38,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr342,fr228,fr151,fr229],[4,122595464,3080769496,1461079864,48957820,40000,1461079864,1355259420,2604698396,1930248424,(-374013507),206598124,38604192,607149352,161348512,100551648,6689291520,3006829776]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr13,fr6,fr337,fr166,fr107,fr167,fr14,fr89,fr354,fr342,fr223,fr493,fr135],[4,122595464,4436028916,1580160268,48957820,40000,853930512,1234868196,3380863160,4611625704,(-876771747),206598124,38604192,50275824,161348512,(-6834161120),732109956,2922159728]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr13,fr38,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr365,fr151,fr342,fr233],[12,367786392,13217179552,2544150936,146873460,120000,4383239592,6124006076,16863743508,15657130648,(-2630315241),619794372,115812576,1821448056,150827472,23084424000,484045536,2733380304]⟩,⟨[fr480,fr1,fr34,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr366,fr367,fr342],[4,122595464,1515180008,318010584,48957820,40000,1461079864,7007302104,3989441844,10554440524,7293002984,(-1379529987),206598124,38604192,607149352,1916643248,100551648,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr16,fr3,fr13,fr316,fr71,fr312,fr350,fr337,fr166,fr107,fr90,fr181,fr352,fr340],[12,367786392,619794372,7148332144,2948153696,146873460,120000,159333192,1846685088,1832192192,5288812652,14905187716,3360210896,15080792760,2863924425,115812576,142321752,484045536]⟩,⟨[fr480,fr1,fr92,fr34,fr15,fr311,fr3,fr13,fr38,fr337,fr166,fr107,fr90,fr181,fr39,fr494,fr354,fr340],[4,122595464,206598124,1275708380,2093680316,848050312,48957820,40000,1461079864,1234868196,1800702892,4611625704,876771747,38604192,607149352,1580160268,50275824,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr2,fr311,fr3,fr13,fr38,fr350,fr337,fr107,fr90,fr181,fr39,fr365,fr151,fr340],[4,122595464,206598124,4253872056,392486928,455563384,48957820,40000,1461079864,2193189820,5621247836,4611625704,876771747,38604192,607149352,50275824,7694808000,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr90,fr181,fr39,fr366,fr367,fr340],[4,122595464,206598124,1515180008,318010584,48957820,40000,1461079864,7007302104,3989441844,10554440524,7293002984,1379529987,38604192,607149352,1916643248,100551648,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr16,fr3,fr13,fr316,fr71,fr312,fr350,fr337,fr166,fr107,fr81,fr183,fr352,fr340],[12,367786392,619794372,7148332144,2948153696,146873460,120000,159333192,1846685088,1832192192,5288812652,14905187716,3360210896,15080792760,115812576,2863924425,142321752,484045536]⟩,⟨[fr480,fr1,fr92,fr34,fr15,fr311,fr3,fr13,fr38,fr337,fr166,fr107,fr81,fr183,fr39,fr494,fr354,fr340],[4,122595464,206598124,1275708380,2093680316,848050312,48957820,40000,1461079864,1234868196,1800702892,4611625704,38604192,876771747,607149352,1580160268,50275824,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr2,fr311,fr3,fr13,fr38,fr350,fr337,fr107,fr81,fr183,fr39,fr365,fr151,fr340],[4,122595464,206598124,4253872056,392486928,455563384,48957820,40000,1461079864,2193189820,5621247836,4611625704,38604192,876771747,607149352,50275824,7694808000,161348512]⟩,⟨[fr480,fr1,fr92,fr34,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr81,fr183,fr39,fr366,fr367,fr340],[4,122595464,206598124,1515180008,318010584,48957820,40000,1461079864,7007302104,3989441844,10554440524,7293002984,38604192,1379529987,607149352,1916643248,100551648,161348512]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr312,fr339,fr337,fr184,fr185,fr139,fr492,fr186],[4,206598124,2809717612,567362820,463877908,3301580428,40000,100551648,364736966,489193546,647924212,1626311304,(-2274235516),(-2529177184),(-122595464),38604192,161348512,439142145]⟩,⟨[fr480,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr312,fr339,fr337,fr184,fr185,fr139,fr492,fr187,fr14],[4,2809717612,567362820,463877908,3301580428,40000,100551648,364736966,489193546,647924212,1626311304,(-2274235516),(-2529177184),(-122595464),38604192,161348512,439142145,206598124]⟩,⟨[fr480,fr92,fr34,fr16,fr3,fr13,fr316,fr71,fr312,fr350,fr337,fr166,fr184,fr185,fr139,fr492,fr188,fr352],[12,619794372,7148332144,2948153696,146873460,120000,159333192,1846685088,1832192192,5288812652,14905187716,3360210896,14713006368,(-367786392),115812576,484045536,2863924425,142321752]⟩,⟨[fr480,fr92,fr34,fr15,fr311,fr3,fr13,fr38,fr337,fr166,fr184,fr185,fr139,fr492,fr188,fr39,fr494,fr354],[4,206598124,1275708380,2093680316,848050312,48957820,40000,1461079864,1234868196,1800702892,4489030240,(-122595464),38604192,161348512,876771747,607149352,1580160268,50275824]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr13,fr38,fr71,fr337,fr166,fr182,fr184,fr185,fr139,fr492,fr188,fr39,fr365],[4,206598124,4709435440,848050312,48957820,40000,1173555836,575048056,(-502758240),1779939986,868813218,4489030240,(-122595464),38604192,161348512,876771747,319625324,50275824]⟩,⟨[fr480,fr92,fr34,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr184,fr185,fr139,fr492,fr188,fr39,fr366,fr367],[4,206598124,1515180008,318010584,48957820,40000,1461079864,7007302104,3989441844,10554440524,7170407520,(-122595464),38604192,161348512,1379529987,607149352,1916643248,100551648]⟩,⟨[fr480,fr92,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr312,fr339,fr337,fr212,fr213,fr139,fr492,fr214],[12,619794372,8429152836,1702088460,1391633724,9904741284,120000,301654944,1094210898,1467580638,1943772636,4878933912,(-6822706548),(-7464936088),122595464,115812576,484045536,1317426435]⟩,⟨[fr480,fr2,fr3,fr4,fr13,fr5,fr337,fr212,fr213,fr139,fr492,fr215,fr14,fr497,fr151,fr135,fr498,fr136],[60,72829372104,11820950112,11086582812,600000,1508274720,5810727504,42523840048,612977320,579062880,2420227680,(-66911199),3098971860,66540433740,55993041552,43832395920,5810727504,12808957680]⟩,⟨[fr480,fr34,fr2,fr3,fr13,fr5,fr6,fr337,fr212,fr213,fr139,fr492,fr215,fr14,fr151,fr135,fr498,fr500],[12,13308086748,21217824108,146873460,120000,301654944,2561791536,7814095188,21808667384,122595464,115812576,484045536,(-1122040521),619794372,20067874560,8766479184,7814095188,24394669560]⟩,⟨[fr480,fr2,fr3,fr4,fr13,fr5,fr6,fr337,fr212,fr213,fr139,fr492,fr215,fr14,fr151,fr135,fr510,fr494],[30,13125534243,2583453369,2216269719,300000,754137360,6404478840,(-3748679622),7953833276,306488660,289531440,1210113840,(-1696966443),1549485930,24669499089,21916197960,20383788057,16635108435]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr337,fr212,fr213,fr139,fr492,fr215,fr14,fr151,fr135,fr510],[12,13308086748,6581022372,5025807372,4878933912,120000,301654944,2561791536,(-6822706548),(-7464936088),122595464,115812576,484045536,1317426435,619794372,552138912,8766479184,6822706548]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr57,fr337,fr212,fr213,fr139,fr492,fr215,fr14,fr151,fr136,fr341],[12,13308086748,6581022372,5025807372,4878933912,120000,301654944,8766479184,(-6822706548),(-7464936088),122595464,115812576,484045536,1317426435,619794372,552138912,2561791536,6822706548]⟩,⟨[fr480,fr2,fr3,fr13,fr6,fr316,fr74,fr337,fr212,fr213,fr139,fr492,fr215,fr14,fr223,fr493,fr135,fr514],[12,29287857480,146873460,120000,2561791536,301654944,17421336636,11433954516,29048386040,122595464,115812576,484045536,(-1725350409),619794372,2646537924,11132299572,8766479184,30427768440]⟩,⟨[fr480,fr92,fr34,fr3,fr13,fr6,fr316,fr38,fr312,fr74,fr350,fr337,fr166,fr212,fr213,fr139,fr492,fr216],[12,619794372,11282500440,146873460,120000,1141197282,301654944,1420594254,1975096892,1240875620,2964806984,7220979004,4212975512,8763207080,122595464,115812576,484045536,1725350409]⟩,⟨[fr480,fr92,fr34,fr2,fr3,fr13,fr5,fr6,fr38,fr312,fr350,fr339,fr337,fr166,fr217,fr218,fr139,fr492],[14,723093434,11651402698,7901820946,5407541468,140000,351930768,1624487812,1364268980,2499673696,1256603959,2618094549,(-1347956368),2610117107,225715980,429084124,135114672,564719792]⟩,⟨[fr523,fr1,fr37,fr2,fr15,fr77,fr289,fr13,fr5,fr6,fr78,fr73,fr277,fr91,fr92,fr93,fr94,fr95],[5,655149610,1266006835,2403786979,1284522778,1575038156,95104165,50000,125136255,840105900,997049840,3213114477,(-1729614960),2153026472,263054335,643021999,126882055,643021999]⟩,⟨[fr523,fr1,fr37,fr2,fr15,fr77,fr289,fr13,fr5,fr6,fr78,fr73,fr277,fr91,fr98,fr14,fr100,fr95],[5,655149610,1266006835,2403786979,1284522778,1575038156,95104165,50000,125136255,840105900,997049840,3213114477,(-1729614960),2153026472,643021999,263054335,126882055,643021999]⟩,⟨[fr523,fr1,fr37,fr2,fr15,fr77,fr289,fr13,fr5,fr6,fr78,fr73,fr277,fr91,fr102,fr103,fr104,fr95],[5,655149610,1266006835,2403786979,1284522778,1575038156,95104165,50000,125136255,840105900,997049840,3213114477,(-1729614960),2153026472,643021999,263054335,126882055,643021999]⟩]
private theorem frk33:FQ.allOk 17 frc33=true:=by decide +kernel
@[reducible] private noncomputable def frc34:List FQ.C:=[⟨[fr523,fr37,fr2,fr15,fr77,fr289,fr13,fr5,fr6,fr78,fr72,fr277,fr91,fr92,fr111,fr112,fr113,fr95],[5,1266006835,2403786979,1284522778,1575038156,95104165,50000,125136255,840105900,997049840,655149610,(-1729614960),2153026472,678501,262375834,3868264087,126882055,643021999]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr24,fr3,fr12,fr316,fr27,fr9,fr10,fr543,fr28,fr29,fr89,fr352,fr317],[36,8488000368,1845164628,1603777788,28204866916,10164189828,117598320,4813991964,455733280,5632746832,11075656388,30274001440,2696173700,19734373024,(-10415495395),246170448,448088084,802271988]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr24,fr3,fr316,fr27,fr9,fr10,fr543,fr28,fr29,fr89,fr352,fr73,fr340],[36,8488000368,1845164628,1603777788,28204866916,10164189828,117598320,455733280,5632746832,11075656388,30274001440,2696173700,19734373024,(-10415495395),246170448,448088084,4813991964,802271988]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr3,fr12,fr374,fr38,fr8,fr58,fr27,fr29,fr89,fr39,fr375,fr151,fr317],[12,2829333456,615054876,534592596,2880750172,39199440,1604663988,13707688248,3615285456,2851922112,100424596,10826853836,(-6105550687),82056816,3336947256,13707688248,9215544688,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr3,fr374,fr38,fr8,fr58,fr27,fr29,fr89,fr39,fr375,fr151,fr73,fr340],[12,2829333456,615054876,534592596,2880750172,39199440,13707688248,3615285456,2851922112,100424596,10826853836,(-6105550687),82056816,3336947256,13707688248,9215544688,1604663988,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr2,fr3,fr12,fr6,fr58,fr29,fr89,fr375,fr223,fr493,fr135,fr403,fr224,fr317],[12,2829333456,615054876,534592596,5732756524,39199440,1604663988,278338200,100424596,(-6105550687),82056816,13707688248,20042398524,13707688248,10082493024,16559526120,30267298608,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr2,fr3,fr6,fr58,fr29,fr89,fr375,fr223,fr493,fr135,fr403,fr224,fr73,fr340],[12,2829333456,615054876,534592596,5732756524,39199440,278338200,100424596,(-6105550687),82056816,13707688248,20042398524,13707688248,10082493024,16559526120,30267298608,1604663988,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr37,fr2,fr15,fr24,fr3,fr12,fr374,fr38,fr10,fr29,fr89,fr39,fr376,fr317],[4,943111152,205018292,178197532,304694826,923500016,3461905284,950640704,13066480,534887996,502122980,1479566312,5573475376,(-1060250535),27352272,583390144,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr37,fr2,fr15,fr24,fr3,fr374,fr38,fr10,fr29,fr89,fr39,fr376,fr73,fr340],[4,943111152,205018292,178197532,304694826,923500016,3461905284,950640704,13066480,502122980,1479566312,5573475376,(-1060250535),27352272,583390144,50212298,534887996,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr15,fr3,fr12,fr374,fr6,fr7,fr9,fr10,fr29,fr89,fr377,fr317],[4,943111152,205018292,178197532,753156390,1927745976,2350448812,13066480,534887996,1506368940,896176168,2959132624,2959132624,1556491536,(-1060250535),27352272,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr15,fr3,fr374,fr6,fr7,fr9,fr10,fr29,fr89,fr377,fr73,fr340],[4,943111152,205018292,178197532,753156390,1927745976,2350448812,13066480,1506368940,896176168,2959132624,2959132624,1556491536,(-1060250535),27352272,50212298,534887996,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr311,fr3,fr12,fr43,fr38,fr8,fr10,fr29,fr89,fr39,fr378,fr379,fr317],[4,943111152,205018292,178197532,1453525684,56160,13066480,534887996,278174098,1017844384,923443856,4067162596,(-1060250535),27352272,121668216,753156390,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr311,fr3,fr43,fr38,fr8,fr10,fr29,fr89,fr39,fr378,fr379,fr73,fr340],[4,943111152,205018292,178197532,1453525684,56160,13066480,278174098,1017844384,923443856,4067162596,(-1060250535),27352272,121668216,753156390,50212298,534887996,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr3,fr12,fr374,fr6,fr7,fr9,fr89,fr380,fr29,fr317,fr263,fr264,fr382],[61,14382445068,3126528953,2717512363,57598586013,199263820,8157041939,70995229680,13666686562,114354005994,79740389255,417122148,887440371,(-34025248825),1359405313,66557599605,243405653,52362424159]⟩,⟨[fr542,fr1,fr69,fr70,fr3,fr12,fr374,fr38,fr27,fr29,fr89,fr39,fr380,fr317,fr263,fr264,fr151,fr383],[508,119775116304,26037323084,22631086564,1659442960,67930775492,1009549200640,187904921624,637923114040,(-274207273415),3473738544,74090548288,12619365008,11320949164,308525695400,12484806324,210538423476,123422543088]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr374,fr6,fr7,fr27,fr9,fr29,fr89,fr380,fr317,fr271],[4,943111152,205018292,178197532,542867706,3744648792,13066480,534887996,4016983840,896176168,950640704,2771026180,1954886664,(-1173250631),27352272,50212298,89141332,452000384]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr6,fr7,fr27,fr9,fr29,fr89,fr380,fr317,fr381,fr274],[108,25464001104,5535493884,4811333364,16665919982,185462178024,352794960,14441975892,24196756536,25667299008,74817706860,52781939928,2466595603,738511344,150636894,2406815964,803396768,108305504832]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr374,fr6,fr7,fr58,fr27,fr9,fr29,fr89,fr380,fr73,fr340],[300,70733336400,15376371900,13364814900,35630073630,300736676296,979986000,274153764960,61789207992,55026038976,226000192,221386975020,139836494040,(-78388789165),2051420400,3426922062,40116599700,6685599900]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr374,fr6,fr7,fr27,fr9,fr10,fr29,fr89,fr387,fr317],[4,943111152,205018292,178197532,1095113282,2590035044,13066480,534887996,3514860860,896176168,950640704,1666535028,1954886664,552245576,(-1060250535),27352272,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr374,fr6,fr7,fr27,fr9,fr10,fr29,fr89,fr387,fr73,fr340],[4,943111152,205018292,178197532,1095113282,2590035044,13066480,3514860860,896176168,950640704,1666535028,1954886664,552245576,(-1060250535),27352272,50212298,534887996,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr24,fr3,fr12,fr316,fr27,fr9,fr10,fr543,fr28,fr59,fr181,fr352,fr340],[36,8488000368,1845164628,1603777788,28204866916,10164189828,117598320,4813991964,455733280,5632746832,11075656388,30274001440,2696173700,19734373024,(-10415495395),246170448,448088084,802271988]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr3,fr12,fr374,fr38,fr8,fr58,fr27,fr59,fr181,fr39,fr375,fr151,fr340],[12,2829333456,615054876,534592596,2880750172,39199440,1604663988,13707688248,3615285456,2851922112,100424596,10826853836,(-6105550687),82056816,3336947256,13707688248,9215544688,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr2,fr3,fr12,fr6,fr58,fr59,fr181,fr375,fr223,fr493,fr135,fr403,fr224,fr340],[12,2829333456,615054876,534592596,5732756524,39199440,1604663988,278338200,100424596,(-6105550687),82056816,13707688248,20042398524,13707688248,10082493024,16559526120,30267298608,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr37,fr2,fr15,fr24,fr3,fr12,fr374,fr38,fr10,fr59,fr181,fr39,fr376,fr340],[4,943111152,205018292,178197532,304694826,923500016,3461905284,950640704,13066480,534887996,502122980,1479566312,5573475376,(-1060250535),27352272,583390144,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr15,fr3,fr12,fr374,fr6,fr7,fr9,fr10,fr59,fr181,fr377,fr340],[4,943111152,205018292,178197532,753156390,1927745976,2350448812,13066480,534887996,1506368940,896176168,2959132624,2959132624,1556491536,(-1060250535),27352272,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr311,fr3,fr12,fr43,fr38,fr8,fr10,fr59,fr181,fr39,fr378,fr379,fr340],[4,943111152,205018292,178197532,1453525684,56160,13066480,534887996,278174098,1017844384,923443856,4067162596,(-1060250535),27352272,121668216,753156390,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr59,fr181,fr380,fr340],[300,70733336400,15376371900,13364814900,35630073630,300736676296,979986000,40116599700,274153764960,61789207992,55026038976,226000192,221386975020,139836494040,(-78388789165),2051420400,3426922062,6685599900]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr374,fr6,fr7,fr27,fr9,fr10,fr59,fr181,fr387,fr340],[4,943111152,205018292,178197532,1095113282,2590035044,13066480,534887996,3514860860,896176168,950640704,1666535028,1954886664,552245576,(-1060250535),27352272,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr24,fr3,fr12,fr316,fr27,fr9,fr10,fr543,fr28,fr61,fr81,fr352,fr340],[36,8488000368,1845164628,1603777788,28204866916,10164189828,117598320,4813991964,455733280,5632746832,11075656388,30274001440,2696173700,19734373024,10415495395,246170448,448088084,802271988]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr3,fr12,fr374,fr38,fr8,fr58,fr27,fr61,fr81,fr39,fr375,fr151,fr340],[12,2829333456,615054876,534592596,2880750172,39199440,1604663988,13707688248,3615285456,2851922112,100424596,10826853836,6105550687,82056816,3336947256,13707688248,9215544688,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr2,fr3,fr12,fr6,fr58,fr61,fr81,fr375,fr223,fr493,fr135,fr403,fr224,fr340],[12,2829333456,615054876,534592596,5732756524,39199440,1604663988,278338200,100424596,6105550687,82056816,13707688248,20042398524,13707688248,10082493024,16559526120,30267298608,267423996]⟩,⟨[fr542,fr1,fr69,fr70,fr37,fr2,fr15,fr24,fr3,fr12,fr374,fr38,fr10,fr61,fr81,fr39,fr376,fr340],[4,943111152,205018292,178197532,304694826,923500016,3461905284,950640704,13066480,534887996,502122980,1479566312,5573475376,1060250535,27352272,583390144,50212298,89141332]⟩]
private theorem frk34:FQ.allOk 17 frc34=true:=by decide +kernel
@[reducible] private noncomputable def frc35:List FQ.C:=[⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr15,fr3,fr12,fr374,fr6,fr7,fr9,fr10,fr61,fr81,fr377,fr340],[4,943111152,205018292,178197532,753156390,1927745976,2350448812,13066480,534887996,1506368940,896176168,2959132624,2959132624,1556491536,1060250535,27352272,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr15,fr311,fr3,fr12,fr43,fr38,fr8,fr10,fr61,fr81,fr39,fr378,fr379,fr340],[4,943111152,205018292,178197532,1453525684,56160,13066480,534887996,278174098,1017844384,923443856,4067162596,1060250535,27352272,121668216,753156390,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr374,fr6,fr7,fr58,fr27,fr9,fr61,fr81,fr380,fr340],[300,70733336400,15376371900,13364814900,35630073630,300736676296,979986000,40116599700,274153764960,61789207992,55026038976,226000192,221386975020,139836494040,78388789165,2051420400,3426922062,6685599900]⟩,⟨[fr542,fr1,fr69,fr70,fr34,fr2,fr3,fr12,fr374,fr6,fr7,fr27,fr9,fr10,fr61,fr81,fr387,fr340],[4,943111152,205018292,178197532,1095113282,2590035044,13066480,534887996,3514860860,896176168,950640704,1666535028,1954886664,552245576,1060250535,27352272,50212298,89141332]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr316,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378],[1,235777788,51254573,1354854361,80238110,308717291,305450671,133721999,224044042,25106149,433701172,6838068,44549383,22285333,448397193,739783156,1964936909,995021529]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378,fr377],[2,471555576,102509146,2634390275,963872988,517009986,510476746,267443998,448088084,867402344,13676136,89098766,44570666,1298492770,1479566312,4733270586,1990043058,25106149]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378,fr380],[12,2829333456,615054876,15806341650,4276868988,3604182896,3564983456,1604663988,2688528504,6083129279,82056816,534592596,267423996,5782464700,8877397872,30910238416,9429643448,150636894]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr4,fr12,fr6,fr66,fr307,fr92,fr317,fr151,fr135,fr401,fr378,fr387],[6,1414666728,307527438,7903170825,1385250024,2053152938,2033553218,802331994,1344264252,3104330012,41028408,267296298,133711998,1886986390,4438698936,15204057718,4965883214,75318447]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr12,fr5,fr63,fr66,fr307,fr92,fr317,fr396,fr151,fr163,fr341,fr352],[36,8488000368,1845164628,29767706004,13963784208,117598320,4813991964,455733280,49931922504,2240440447,246170448,1603777788,802271988,17670431936,60127195572,27780609728,2240440420,448088084]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr16,fr276,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr310,fr76,fr412],[1,51254573,44549383,1123883707,1773418002,1378504793,640184365,3266623,3,133721999,25106149,224044042,291695072,235777788,980863052,6838068,739783159,22285333]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr310,fr76,fr413,fr414],[12,615054876,534592596,13486604484,8477328724,6299107676,2599936936,2560737496,1604663988,301273788,2688528504,3500340864,2829333456,16891831544,82056816,11438135368,640184365,267423996]⟩,⟨[fr544,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr72,fr73,fr29,fr314,fr76,fr42,fr414],[12,615054876,13486604484,2178221048,2599936936,2560737496,1604663988,301273788,2688528504,922050668,9799448540,2829333456,16891831544,(-394013917),82056816,11438135368,534592596,267423996]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr29,fr314,fr76,fr112,fr185,fr414],[12,615054876,534592596,13486604484,2178221048,2599936936,2560737496,1604663988,301273788,2688528504,922050668,9799448540,(-394013917),82056816,11438135368,16891831544,(-2829333456),267423996]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr29,fr314,fr76,fr212,fr213,fr414],[12,615054876,534592596,13486604484,2178221048,2599936936,2560737496,1604663988,301273788,2688528504,922050668,9799448540,(-394013917),82056816,11438135368,(-15948720392),943111152,267423996]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr71,fr29,fr314,fr76,fr217,fr218,fr414],[12,615054876,534592596,13486604484,2178221048,2599936936,2560737496,1604663988,301273788,2688528504,922050668,9799448540,(-394013917),82056816,11438135368,14062498088,2829333456,267423996]⟩,⟨[fr544,fr309,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr38,fr71,fr72,fr73,fr84,fr315,fr14,fr414,fr76],[12,534592596,13486604484,8477328724,6299107676,2599936936,2560737496,1604663988,301273788,2688528504,3500340864,2829333456,16891831544,640184365,82056816,615054876,267423996,11438135368]⟩,⟨[fr544,fr1,fr309,fr2,fr3,fr13,fr5,fr6,fr82,fr221,fr84,fr315,fr14,fr414,fr151,fr107,fr135,fr545],[2,471555576,89098766,2013359280,390633791,267443998,50212298,448088084,384100551,1863666863,192050274,13676136,102509146,44570666,1803997550,1468962108,1479566312,256033456]⟩,⟨[fr544,fr1,fr309,fr34,fr2,fr3,fr13,fr5,fr6,fr221,fr315,fr59,fr14,fr414,fr151,fr107,fr135,fr546],[4,943111152,178197532,1536402204,7099522968,13066480,534887996,100424596,896176168,2959132624,27352272,3,205018292,89141332,6680799508,2937924216,2959132624,2560737496]⟩,⟨[fr544,fr1,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr84,fr315,fr14,fr414,fr223,fr135,fr107,fr554],[12,2829333456,534592596,2048469116,13616356416,2599936936,2560737496,1604663988,301273788,2688528504,640184365,82056816,615054876,267423996,9799448540,8877397872,8813772648,11438135368]⟩,⟨[fr544,fr1,fr2,fr24,fr3,fr13,fr5,fr6,fr7,fr8,fr277,fr107,fr329,fr330,fr328,fr433,fr151,fr278],[1,235777788,650997035,256083823,3266620,133721999,25106149,224044042,384100551,1123883707,(-558127555),734481054,51254573,44549383,6838068,22285333,1670199877,640184374]⟩,⟨[fr544,fr1,fr34,fr15,fr3,fr4,fr13,fr5,fr43,fr38,fr8,fr91,fr107,fr329,fr330,fr328,fr433,fr279],[6,1414666728,4396239742,1844286098,1693982385,1674382665,802331994,150636894,596892068,1344264252,1750170432,1291988675,4406886324,307527438,267296298,41028408,133711998,5058007776]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr277,fr107,fr329,fr330,fr328,fr433,fr223,fr135,fr282],[3,707333364,512117279,3404089104,649984234,640184374,401165997,75318447,672132126,(-394013917),2203443162,153763719,133648149,20514204,66855999,2449862135,2219349468,2859533842]⟩,⟨[fr544,fr1,fr309,fr34,fr15,fr3,fr4,fr13,fr5,fr6,fr124,fr107,fr59,fr14,fr338,fr414,fr560,fr135],[4,943111152,178197532,4495534828,2785231116,2379574136,2366507656,534887996,100424596,896176168,4538785472,2937924216,625126273,205018292,27352272,89141332,5325640280,2959132624]⟩,⟨[fr544,fr1,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr107,fr147,fr42,fr349,fr430,fr149,fr151,fr135],[12,2829333456,615054876,13486604484,13616356416,2599936936,2560737496,1604663988,301273788,2688528504,8813772648,(-394013917),534592596,82056816,267423996,11438135368,9799448540,8877397872]⟩,⟨[fr570,fr92,fr34,fr311,fr276,fr3,fr13,fr316,fr38,fr72,fr73,fr74,fr411,fr75,fr76,fr481,fr39,fr571],[8,459293352,9525572963,127729211,8260343128,857285136,800,127729211,3405102738,301284208,18725055740,13990364656,27509447,231330104,11538575854,122380640,3750817938,7219967406]⟩,⟨[fr570,fr92,fr2,fr276,fr3,fr13,fr316,fr38,fr71,fr312,fr72,fr74,fr411,fr75,fr76,fr481,fr39,fr497],[16,918586704,18398965554,16520686256,1714570272,1600,255458422,6391701961,70631764,255458422,602568416,27654639126,55018894,462660208,4352095968,244761280,7083132361,4285120928]⟩,⟨[fr570,fr92,fr37,fr311,fr276,fr3,fr13,fr5,fr316,fr63,fr72,fr73,fr74,fr75,fr76,fr481,fr151,fr352],[12,688940028,9989737376,397914669,2932469464,1285927704,1200,22308835,266868199,9458045228,451926312,9728815032,7743722125,346995156,8128479492,183570960,13241824859,26209294]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr79,fr75,fr313,fr481],[20,1148233380,28892574720,10129094884,3692452448,6858574296,10460284672,8317071832,2000,525643880,786278820,5400076760,753210520,13637062192,322203691,578325260,12258651056,305951600]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr79,fr75,fr313,fr340],[20,1148233380,28892574720,10129094884,3692452448,6858574296,10460284672,8317071832,2000,525643880,786278820,5400076760,753210520,13637062192,628155291,578325260,12258651056,305951600]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr29,fr81,fr313,fr340],[20,1148233380,28892574720,10129094884,3692452448,6858574296,10460284672,8317071832,2000,525643880,786278820,5400076760,753210520,13637062192,2363131071,578325260,12258651056,305951600]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr112,fr185,fr340],[20,1148233380,28892574720,10129094884,3692452448,6858574296,10460284672,8317071832,2000,525643880,786278820,5400076760,2363131071,578325260,12258651056,13637062192,(-753210520),305951600]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr212,fr213,fr340],[60,3444700140,86677724160,30387284652,11077357344,20575722888,31380854016,24951215496,6000,1576931640,2358836460,16200230280,7089393213,1734975780,36775953168,(-40157976056),753210520,917854800]⟩]
private theorem frk35:FQ.allOk 17 frc35=true:=by decide +kernel
@[reducible] private noncomputable def frc36:List FQ.C:=[⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr217,fr218,fr340],[20,1148233380,28892574720,10129094884,3692452448,6858574296,10460284672,8317071832,2000,525643880,786278820,5400076760,2363131071,578325260,12258651056,12883851672,753210520,305951600]⟩,⟨[fr570,fr92,fr2,fr3,fr13,fr316,fr57,fr38,fr71,fr312,fr72,fr73,fr74,fr83,fr87,fr85,fr61,fr340],[4,229646676,9640713740,428642568,400,105128776,1603738368,157255764,1006409832,105128776,150642104,643482968,5883643720,2819530952,3800058200,115665052,916333677,61190320]⟩,⟨[fr570,fr92,fr2,fr3,fr13,fr316,fr57,fr38,fr71,fr312,fr72,fr74,fr83,fr221,fr87,fr88,fr89,fr340],[4,229646676,10284196708,428642568,400,105128776,2247221336,157255764,362926864,105128776,150642104,6527126688,2176047984,643482968,3800058200,569338521,115665052,61190320]⟩,⟨[fr570,fr92,fr2,fr3,fr13,fr316,fr57,fr38,fr71,fr312,fr72,fr74,fr83,fr221,fr87,fr90,fr81,fr340],[4,229646676,10284196708,428642568,400,105128776,2247221336,157255764,362926864,105128776,150642104,6527126688,2176047984,643482968,3800058200,569338521,115665052,61190320]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr14,fr93,fr94,fr322,fr317],[6,225963156,3252024700,6002745970,1720206759,1077242907,600,157693164,4388301792,235883646,8768615924,5415747716,192013537,344470014,3064662764,173497578,3064662764,91785480]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr14,fr94,fr322,fr93,fr317],[6,225963156,3252024700,6002745970,1720206759,1077242907,600,157693164,4388301792,235883646,8768615924,5415747716,192013537,344470014,173497578,3064662764,3064662764,91785480]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr98,fr324,fr100,fr322,fr349],[6,225963156,3252024700,6002745970,1720206759,1077242907,600,157693164,4388301792,235883646,8768615924,5415747716,192013537,3064662764,344470014,173497578,3064662764,91785480]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr324,fr100,fr322,fr98,fr349],[6,225963156,3252024700,6002745970,1720206759,1077242907,600,157693164,4388301792,235883646,8768615924,5415747716,192013537,344470014,173497578,3064662764,3064662764,91785480]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr91,fr107,fr324,fr104,fr322,fr483,fr349],[6,225963156,3252024700,6002745970,1720206759,1077242907,600,157693164,4388301792,235883646,5415747716,192013537,3490035132,344470014,173497578,3064662764,3064662764,91785480]⟩,⟨[fr570,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr74,fr339,fr124,fr337,fr59,fr14,fr126,fr340],[12,451926312,58785663522,22097816262,4777265482,1200,315386328,471767292,3240046056,15534644924,25352856370,8017311538,19510834802,(-11257357594),5320045603,688940028,346995156,183570960]⟩,⟨[fr570,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr38,fr312,fr73,fr339,fr337,fr130,fr131,fr317,fr132,fr133],[6,225963156,344470014,1499746912,5902180396,5660026,600,157693164,235883646,1462767264,4689055914,2626778259,(-4089545523),777597689,173497578,91785480,11294550675,10607966998]⟩,⟨[fr570,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr339,fr337,fr138,fr14,fr139,fr492],[20,753210520,35751149016,3270520588,3692452448,17318858968,1458497536,2000,525643880,786278820,5400076760,12883851672,6858574296,(-12258651056),2363131071,1148233380,578325260,305951600]⟩,⟨[fr570,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr337,fr147,fr148,fr349,fr136,fr341,fr162,fr577],[24,903852624,1377880056,14157402640,16603979560,14032124152,2400,630772656,19440276336,19512259960,(-16736200244),2329302541,693990312,367141920,943534584,16736200244,10129094884,34671089664]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr3,fr13,fr5,fr57,fr337,fr107,fr147,fr148,fr349,fr164,fr151,fr353,fr582],[16,602568416,918586704,23900338596,35612524976,1714570272,1600,263259340,11387626584,786278820,10879317992,1691898127,462660208,244761280,18803118572,27980729312,157255764,11387626584]⟩,⟨[fr570,fr1,fr15,fr311,fr3,fr13,fr316,fr312,fr74,fr350,fr166,fr107,fr167,fr14,fr89,fr353,fr342,fr170],[32,1205136832,135372488289,5667397273,3429140544,3200,526518680,7591751056,1754120081,3720024003,45497018944,3733424692,(-7070800392),1837173408,925320416,314511528,489522560,50293099794]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr13,fr74,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr135,fr602,fr603,fr604],[5,188302630,504194555,36954331841,535803210,500,8743977910,2025028785,6958420180,1863205655,287058345,144581315,405005757,76487900,2846906646,1423453323,273594787,25448457745]⟩,⟨[fr570,fr1,fr15,fr3,fr13,fr74,fr337,fr182,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr602,fr605],[8,301284208,64660950916,857285136,800,78651315572,1051287760,20555160444,88976597472,(-24354390229),459293352,231330104,210257552,122380640,24932677036,5430553952,526518680,86134611084]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr13,fr74,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr602,fr604],[4,150642104,1497734792,19057425652,428642568,400,6995182328,525643880,3377977848,669780163,229646676,115665052,105128776,61190320,2188758296,2715276976,263259340,8320595568]⟩]
private theorem frk36:FQ.allOk 17 frc36=true:=by decide +kernel
@[reducible] private noncomputable def frc37:List FQ.C:=[⟨[fr570,fr1,fr15,fr3,fr13,fr316,fr74,fr337,fr182,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr605],[32,1205136832,201516526884,3429140544,3200,526518680,257477985508,2099076320,62476191276,272716438448,(-74316553831),1837173408,925320416,314511528,489522560,84198407084,22775253168,268983013756]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr13,fr74,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr604,fr606],[4,150642104,1497734792,19057425652,428642568,400,6995182328,525643880,3377977848,669780163,229646676,115665052,105128776,61190320,2188758296,2715276976,8320595568,263259340]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr13,fr316,fr74,fr337,fr107,fr167,fr14,fr89,fr342,fr172,fr135,fr604,fr611],[4,150642104,1918249896,10752252348,428642568,400,105128776,6995182328,105128776,2536947640,354393835,229646676,115665052,61190320,3029788504,2925534528,3694929424,157255764]⟩,⟨[fr570,fr1,fr3,fr13,fr316,fr71,fr74,fr350,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr163,fr341,fr532],[32,1205136832,3429140544,3200,526518680,31458829071,24502629553,26468533475,45497018944,3733424692,(-7070800392),1837173408,925320416,314511528,489522560,8683575903,36007657801,50293099794]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr13,fr316,fr71,fr337,fr182,fr107,fr167,fr14,fr89,fr353,fr342,fr163,fr534],[20,753210520,60055110784,7190642655,2143212840,2000,329074175,34975911640,1311922700,5424742828,35956267152,(-4419250245),1148233380,578325260,196569705,305951600,20741378410,19001127708]⟩,⟨[fr570,fr1,fr15,fr311,fr3,fr13,fr38,fr74,fr337,fr166,fr107,fr167,fr14,fr89,fr39,fr354,fr342,fr170],[4,150642104,14454609987,1136185491,428642568,400,1620023028,443272239,(-610541611),5251630019,1105606866,(-884724849),229646676,115665052,1462767264,52564388,61190320,5335242705]⟩,⟨[fr570,fr1,fr2,fr3,fr13,fr38,fr74,fr337,fr107,fr167,fr14,fr89,fr39,fr355,fr354,fr342,fr172,fr471],[20,753210520,48810745964,2143212840,2000,8100115140,34975911640,18992398920,49618248280,(-6853851525),1148233380,578325260,7313836320,13933952240,505844668,305951600,20017289160,486045456]⟩,⟨[fr570,fr1,fr37,fr2,fr3,fr13,fr38,fr74,fr337,fr107,fr167,fr14,fr89,fr39,fr355,fr342,fr172,fr472],[4,150642104,2023378672,14011244404,428642568,400,1620023028,6995182328,1269256444,4865202976,(-359080969),229646676,115665052,1462767264,1269256444,61190320,4509302500,105128776]⟩,⟨[fr570,fr1,fr2,fr311,fr3,fr13,fr38,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr173,fr365,fr342,fr151],[12,451926312,12248916344,1706205804,1285927704,1200,4860069084,6786755316,17077128504,13987306008,(-2654174547),688940028,346995156,4388301792,5938191196,157693164,183570960,30077601460]⟩,⟨[fr570,fr1,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr366,fr367,fr342],[12,451926312,25546121860,2683716156,1285927704,1200,4860069084,23669263140,12698112160,33104993232,22397608088,(-4231106187),688940028,346995156,4388301792,6566274888,315386328,183570960]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr3,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr107,fr90,fr181,fr353,fr340],[4,150642104,229646676,5116167052,3266016247,428642568,400,65814835,948968882,2776856598,1852124166,4869788156,817339212,4657769736,883850049,115665052,39313941,61190320]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr15,fr3,fr13,fr38,fr337,fr166,fr107,fr90,fr181,fr39,fr355,fr354,fr340],[4,150642104,229646676,5136286200,1977370740,4328765832,428642568,400,1620023028,1167872624,2830987040,4662435336,884724849,115665052,1462767264,642228744,52564388,61190320]⟩,⟨[fr570,fr1,fr92,fr2,fr3,fr13,fr38,fr74,fr350,fr166,fr182,fr107,fr90,fr181,fr39,fr173,fr365,fr340],[12,451926312,688940028,14505003736,1285927704,1200,4860069084,5062056372,525643880,5689864424,2277452816,13987306008,2654174547,346995156,4388301792,3682103804,157693164,183570960]⟩,⟨[fr570,fr1,fr92,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr90,fr181,fr39,fr366,fr367,fr340],[12,451926312,688940028,25546121860,2683716156,1285927704,1200,4860069084,23669263140,12698112160,33104993232,22397608088,4231106187,346995156,4388301792,6566274888,315386328,183570960]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr3,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr107,fr81,fr183,fr353,fr340],[4,150642104,229646676,5116167052,3266016247,428642568,400,65814835,948968882,2776856598,1852124166,4869788156,817339212,4657769736,115665052,883850049,39313941,61190320]⟩,⟨[fr570,fr1,fr92,fr37,fr2,fr15,fr3,fr13,fr38,fr337,fr166,fr107,fr81,fr183,fr39,fr355,fr354,fr340],[4,150642104,229646676,5136286200,1977370740,4328765832,428642568,400,1620023028,1167872624,2830987040,4662435336,115665052,884724849,1462767264,642228744,52564388,61190320]⟩,⟨[fr570,fr1,fr92,fr2,fr3,fr13,fr38,fr74,fr350,fr166,fr182,fr107,fr81,fr183,fr39,fr173,fr365,fr340],[12,451926312,688940028,14505003736,1285927704,1200,4860069084,5062056372,525643880,5689864424,2277452816,13987306008,346995156,2654174547,4388301792,3682103804,157693164,183570960]⟩,⟨[fr570,fr1,fr92,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr81,fr183,fr39,fr366,fr367,fr340],[12,451926312,688940028,25546121860,2683716156,1285927704,1200,4860069084,23669263140,12698112160,33104993232,22397608088,346995156,4231106187,4388301792,6566274888,315386328,183570960]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr337,fr184,fr185,fr139,fr492,fr186],[20,1148233380,28892574720,10129094884,3692452448,6858574296,10460284672,8317071832,2000,525643880,786278820,5400076760,(-12258651056),(-13637062192),(-753210520),578325260,305951600,2363131071]⟩,⟨[fr570,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr339,fr337,fr184,fr185,fr139,fr492,fr187,fr14],[20,35751149016,3270520588,3692452448,17318858968,1458497536,2000,525643880,786278820,5400076760,6858574296,(-12258651056),(-13637062192),(-753210520),578325260,305951600,2363131071,1148233380]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr184,fr185,fr139,fr492,fr188,fr353],[4,229646676,5116167052,3266016247,428642568,400,65814835,948968882,2776856598,1852124166,4869788156,817339212,4507127632,(-150642104),115665052,61190320,883850049,39313941]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr3,fr13,fr38,fr337,fr166,fr184,fr185,fr139,fr492,fr188,fr39,fr355,fr354],[4,229646676,5136286200,1977370740,4328765832,428642568,400,1620023028,1167872624,2830987040,4511793232,(-150642104),115665052,61190320,884724849,1462767264,642228744,52564388]⟩,⟨[fr570,fr92,fr2,fr3,fr13,fr38,fr74,fr350,fr166,fr182,fr184,fr185,fr139,fr492,fr188,fr39,fr173,fr365],[12,688940028,14505003736,1285927704,1200,4860069084,5062056372,525643880,5689864424,2277452816,13535379696,(-451926312),346995156,183570960,2654174547,4388301792,3682103804,157693164]⟩,⟨[fr570,fr92,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr184,fr185,fr139,fr492,fr188,fr39,fr366,fr367],[12,688940028,25546121860,2683716156,1285927704,1200,4860069084,23669263140,12698112160,33104993232,21945681776,(-451926312),346995156,183570960,4231106187,4388301792,6566274888,315386328]⟩,⟨[fr570,fr92,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr339,fr337,fr212,fr213,fr139,fr492,fr214],[60,3444700140,107253447048,9811561764,11077357344,51956576904,4375492608,6000,1576931640,2358836460,16200230280,20575722888,(-36775953168),(-40157976056),753210520,1734975780,917854800,7089393213]⟩,⟨[fr570,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr312,fr350,fr339,fr166,fr212,fr213,fr139,fr492,fr215,fr14],[12,19737449688,8209767252,3866926548,598164588,1200,315386328,471767292,3240046056,1410487728,991417128,2846793516,1036835144,150642104,346995156,183570960,(-282452049),688940028]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr13,fr316,fr38,fr312,fr74,fr350,fr337,fr166,fr212,fr213,fr139,fr492,fr216],[12,688940028,16134779976,2367713892,1285927704,1200,315386328,471767292,2925534528,5106826632,3590675448,8161878144,3238296456,8639840552,150642104,346995156,183570960,1708015563]⟩,⟨[fr570,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr312,fr350,fr339,fr337,fr166,fr217,fr218,fr139,fr492],[2,114823338,3352342070,1179993176,832789124,99694098,200,52564388,78627882,540007676,203697727,259386871,(-188301366),380314903,28048596,75321052,57832526,30595160]⟩,⟨[fr614,fr92,fr2,fr276,fr3,fr13,fr5,fr6,fr316,fr71,fr312,fr63,fr72,fr73,fr74,fr75,fr76,fr481],[4,230805004,7084917506,738626513,336764204,400,104803523,156769308,5,1212817258,5,1904613303,134796640,4080089396,5760626333,34287996,3117430556,176296732]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr72,fr73,fr79,fr75,fr313,fr481],[5,288506255,7200782910,2553269559,2685988464,2521932777,2100977522,500,131004410,195961635,5099860393,2998882871,168495800,3304301097,224476331,42859995,2998882871,220370915]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr79,fr75,fr313,fr340],[15,865518765,21602348730,7659808677,2958104999,5099860393,7565798331,6302932566,1500,393013230,587884905,3896788220,505487400,9912903291,1334541738,128579985,8996648613,661112745]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr73,fr29,fr81,fr313,fr340],[15,865518765,21602348730,7659808677,2958104999,5099860393,7565798331,6302932566,1500,393013230,587884905,3896788220,505487400,9912903291,1720281693,128579985,8996648613,661112745]⟩]
private theorem frk37:FQ.allOk 17 frc37=true:=by decide +kernel
@[reducible] private noncomputable def frc38:List FQ.C:=[⟨[fr614,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr112,fr185,fr340],[15,865518765,21602348730,7659808677,2958104999,5099860393,7565798331,6302932566,1500,393013230,587884905,3896788220,1720281693,128579985,8996648613,9912903291,(-505487400),661112745]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr212,fr213,fr340],[15,865518765,21602348730,7659808677,2958104999,5099860393,7565798331,6302932566,1500,393013230,587884905,3896788220,1720281693,128579985,8996648613,(-9744407491),168495800,661112745]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr29,fr81,fr313,fr217,fr218,fr340],[15,865518765,21602348730,7659808677,2958104999,5099860393,7565798331,6302932566,1500,393013230,587884905,3896788220,1720281693,128579985,8996648613,9407415891,505487400,661112745]⟩,⟨[fr614,fr92,fr2,fr3,fr13,fr316,fr57,fr38,fr71,fr312,fr72,fr74,fr83,fr221,fr87,fr85,fr61,fr340],[1,57701251,2561231734,84191051,100,26200882,507428978,39192327,114941366,26200882,33699160,1602218651,538692929,135861187,975220523,8571999,173530067,44074183]⟩,⟨[fr614,fr92,fr2,fr3,fr13,fr316,fr57,fr38,fr71,fr312,fr72,fr74,fr83,fr221,fr87,fr88,fr89,fr340],[1,57701251,2561231734,84191051,100,26200882,507428978,39192327,114941366,26200882,33699160,1602218651,538692929,135861187,975220523,147814070,8571999,44074183]⟩,⟨[fr614,fr92,fr2,fr3,fr13,fr316,fr57,fr38,fr71,fr312,fr72,fr74,fr83,fr221,fr87,fr90,fr81,fr340],[1,57701251,2561231734,84191051,100,26200882,507428978,39192327,114941366,26200882,33699160,1602218651,538692929,135861187,975220523,147814070,8571999,44074183]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr14,fr93,fr94,fr322,fr317],[6,202194960,3467253610,5838503056,1650093978,1144947672,600,157205292,4205837940,235153962,8561178950,5173685882,176672206,346207506,2998882871,51431994,2998882871,264445098]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr14,fr94,fr322,fr93,fr317],[6,202194960,3467253610,5838503056,1650093978,1144947672,600,157205292,4205837940,235153962,8561178950,5173685882,176672206,346207506,51431994,2998882871,2998882871,264445098]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr98,fr324,fr100,fr322,fr349],[6,202194960,3467253610,5838503056,1650093978,1144947672,600,157205292,4205837940,235153962,8561178950,5173685882,176672206,2998882871,346207506,51431994,2998882871,264445098]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr73,fr74,fr91,fr324,fr100,fr322,fr98,fr349],[6,202194960,3467253610,5838503056,1650093978,1144947672,600,157205292,4205837940,235153962,8561178950,5173685882,176672206,346207506,51431994,2998882871,2998882871,264445098]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr74,fr91,fr107,fr324,fr104,fr322,fr483,fr349],[6,202194960,3467253610,5838503056,1650093978,1144947672,600,157205292,4205837940,235153962,5173685882,176672206,3434352534,346207506,51431994,2998882871,2998882871,264445098]⟩,⟨[fr614,fr1,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr74,fr339,fr124,fr337,fr59,fr14,fr126,fr340],[6,202194960,29421420093,10918694971,2432039363,600,157205292,235153962,1558715288,7664587344,12631694143,3990754651,9754052469,(-5549469939),2638923171,346207506,51431994,264445098]⟩,⟨[fr614,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr38,fr312,fr73,fr339,fr337,fr130,fr131,fr317,fr132,fr133],[18,606584880,1038622518,4813838086,17403518404,106168678,1800,471615876,705461886,4205837940,13890529086,7890955404,(-12096793344),2281140533,154295982,793335294,33813773880,31645748866]⟩,⟨[fr614,fr1,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr339,fr337,fr138,fr14,fr139,fr492],[15,505487400,26702209123,2559948284,2958104999,12665658724,1203072173,1500,393013230,587884905,3896788220,9407415891,5099860393,(-8996648613),1720281693,865518765,128579985,661112745]⟩,⟨[fr614,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr337,fr147,fr148,fr349,fr136,fr341,fr162,fr577],[8,269593280,461610008,4946344008,5396836208,4723307800,800,209607056,6234861152,6379032240,(-5479084476),747265599,68575992,352593464,313538616,5479084476,3404359412,11521252656]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr3,fr13,fr5,fr57,fr337,fr107,fr147,fr148,fr349,fr164,fr151,fr353,fr582],[16,539186560,923220016,23826351852,35864773584,1347056816,1600,262444804,10902029224,783846540,10725966504,1704527765,137151984,705186928,19195270964,27893774384,156769308,10902029224]⟩,⟨[fr614,fr1,fr15,fr311,fr3,fr13,fr316,fr312,fr74,fr350,fr166,fr107,fr167,fr14,fr89,fr353,fr342,fr170],[96,3235119360,413073371609,15625902481,8082340896,9600,1574668824,21804058448,3549035817,10384070955,138770730912,13413356724,(-21715077504),5539320096,822911904,940615848,4231121568,151367815074]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr13,fr74,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr135,fr602,fr603,fr604],[20,673983200,1729490100,145110360304,1683821020,2000,34867217980,7793576440,27034994660,7240985905,1154025020,171439980,1558715288,881483660,10902029224,5451014612,1034697648,98945539620]⟩]
private theorem frk38:FQ.allOk 17 frc38=true:=by decide +kernel
@[reducible] private noncomputable def frc39:List FQ.C:=[⟨[fr614,fr1,fr15,fr3,fr13,fr74,fr337,fr182,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr602,fr605],[8,269593280,64169902260,673528408,800,78116789452,1048035280,20469570308,88553488504,(-24242614995),461610008,68575992,209607056,352593464,24608360900,5188569808,524889608,85532983948]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr13,fr74,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr602,fr604],[4,134796640,1380595668,19088974640,336764204,400,6973443596,524017640,3337603636,672173945,230805004,34287996,104803528,176296732,2069395296,2594284904,262444804,8407433796]⟩,⟨[fr614,fr1,fr15,fr3,fr13,fr316,fr74,fr337,fr182,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr605],[32,1078373120,199729086572,2694113632,3200,524889608,255516635340,2092582688,62194920932,271281395952,(-73940928429),1846440032,274303968,313538616,1410373856,82949200164,21804058448,266810277044]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr13,fr74,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr172,fr135,fr604,fr606],[4,134796640,1380595668,19088974640,336764204,400,6973443596,524017640,3337603636,672173945,230805004,34287996,104803528,176296732,2069395296,2594284904,8407433796,262444804]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr13,fr316,fr74,fr337,fr107,fr167,fr14,fr89,fr342,fr172,fr135,fr604,fr611],[4,134796640,1799809780,10809495928,336764204,400,104803528,6973443596,104803528,2499175412,357763361,230805004,34287996,176296732,2907823520,2803891960,3796078564,156769308]⟩,⟨[fr614,fr1,fr3,fr13,fr316,fr71,fr74,fr350,fr337,fr107,fr167,fr14,fr89,fr353,fr342,fr163,fr341,fr532],[32,1078373120,2694113632,3200,524889608,31476081677,24311467091,26589812137,46256910304,4471118908,(-7238359168),1846440032,274303968,313538616,1410373856,9672023229,35605108795,50455938358]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr13,fr316,fr71,fr337,fr182,fr107,fr167,fr14,fr89,fr353,fr342,fr163,fr534],[20,673983200,59644043196,7058526065,1683821020,2000,328056005,34867217980,1307864180,5520540952,36145733948,(-4523974480),1154025020,171439980,195961635,881483660,21239681450,18491965472]⟩,⟨[fr614,fr1,fr15,fr311,fr3,fr13,fr38,fr74,fr337,fr166,fr107,fr167,fr14,fr89,fr39,fr354,fr342,fr170],[4,134796640,14573337027,1070880971,336764204,400,1558715288,402086035,(-546863331),5286173647,1195841694,(-905666864),230805004,34287996,1401945980,52401764,176296732,5358540293]⟩,⟨[fr614,fr1,fr2,fr3,fr13,fr38,fr74,fr337,fr107,fr167,fr14,fr89,fr39,fr355,fr354,fr342,fr172,fr471],[20,673983200,50293586746,1683821020,2000,7793576440,34867217980,18511932565,48471706910,(-6669779390),1154025020,171439980,7009729900,13750399295,476153327,881483660,19814485635,428289014]⟩,⟨[fr614,fr1,fr37,fr2,fr3,fr13,fr38,fr74,fr337,fr107,fr167,fr14,fr89,fr39,fr355,fr342,fr172,fr472],[2,67398320,952306654,7029202648,168382102,200,779357644,3486721798,660809939,2466404056,(-190824612),115402502,17143998,700972990,660809939,88148366,2219525227,52401764]⟩,⟨[fr614,fr1,fr2,fr311,fr3,fr13,fr38,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr173,fr365,fr342,fr151],[9,303292440,9263613862,1149030018,757719459,900,3507109398,5116532433,13021527591,10728454251,(-2037750444),519311259,77147991,3154378455,4453927637,117903969,396667647,22502255108]⟩,⟨[fr614,fr1,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr167,fr14,fr89,fr39,fr366,fr367,fr342],[1,33699160,2135525191,172173295,84191051,100,389678822,1915534194,1045518699,2750211683,1890740659,(-357421126),57701251,8571999,350486495,517348824,26200882,44074183]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr3,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr107,fr90,fr181,fr353,fr340],[12,404389920,692415012,14850897764,10377071415,1010292612,1200,196833603,2725507306,8867463082,5651763354,15014501264,2331840100,14290654180,2714384688,102863988,117576981,528890196]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr15,fr3,fr13,fr38,fr337,fr166,fr107,fr90,fr181,fr39,fr355,fr354,fr340],[3,101097480,173103753,3783995401,1574544892,3124000571,252573153,300,1169036466,929487575,2088520817,3576151417,679250148,25715997,1051459485,536474345,39301323,132222549]⟩,⟨[fr614,fr1,fr92,fr2,fr3,fr13,fr38,fr74,fr350,fr166,fr182,fr107,fr90,fr181,fr39,fr173,fr365,fr340],[6,202194960,346207506,7394087010,505146306,600,2338072932,2889013294,262008820,2723536419,1191496395,7152302834,1358500296,51431994,2102918970,1750940656,78602646,264445098]⟩,⟨[fr614,fr1,fr92,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr90,fr181,fr39,fr366,fr367,fr340],[1,33699160,57701251,2135525191,172173295,84191051,100,389678822,1915534194,1045518699,2750211683,1890740659,357421126,8571999,350486495,517348824,26200882,44074183]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr3,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr107,fr81,fr183,fr353,fr340],[12,404389920,692415012,14850897764,10377071415,1010292612,1200,196833603,2725507306,8867463082,5651763354,15014501264,2331840100,14290654180,102863988,2714384688,117576981,528890196]⟩,⟨[fr614,fr1,fr92,fr37,fr2,fr15,fr3,fr13,fr38,fr337,fr166,fr107,fr81,fr183,fr39,fr355,fr354,fr340],[3,101097480,173103753,3783995401,1574544892,3124000571,252573153,300,1169036466,929487575,2088520817,3576151417,25715997,679250148,1051459485,536474345,39301323,132222549]⟩,⟨[fr614,fr1,fr92,fr2,fr3,fr13,fr38,fr74,fr350,fr166,fr182,fr107,fr81,fr183,fr39,fr173,fr365,fr340],[6,202194960,346207506,7394087010,505146306,600,2338072932,2889013294,262008820,2723536419,1191496395,7152302834,51431994,1358500296,2102918970,1750940656,78602646,264445098]⟩,⟨[fr614,fr1,fr92,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr107,fr81,fr183,fr39,fr366,fr367,fr340],[1,33699160,57701251,2135525191,172173295,84191051,100,389678822,1915534194,1045518699,2750211683,1890740659,8571999,357421126,350486495,517348824,26200882,44074183]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr337,fr184,fr185,fr139,fr492,fr186],[15,865518765,21602348730,7659808677,2958104999,5099860393,7565798331,6302932566,1500,393013230,587884905,3896788220,(-8996648613),(-9912903291),(-505487400),128579985,661112745,1720281693]⟩,⟨[fr614,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr339,fr337,fr184,fr185,fr139,fr492,fr187,fr14],[15,26702209123,2559948284,2958104999,12665658724,1203072173,1500,393013230,587884905,3896788220,5099860393,(-8996648613),(-9912903291),(-505487400),128579985,661112745,1720281693,865518765]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr13,fr316,fr312,fr74,fr350,fr337,fr166,fr184,fr185,fr139,fr492,fr188,fr353],[12,692415012,14850897764,10377071415,1010292612,1200,196833603,2725507306,8867463082,5651763354,15014501264,2331840100,13886264260,(-404389920),102863988,528890196,2714384688,117576981]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr3,fr13,fr38,fr337,fr166,fr184,fr185,fr139,fr492,fr188,fr39,fr355,fr354],[3,173103753,3783995401,1574544892,3124000571,252573153,300,1169036466,929487575,2088520817,3475053937,(-101097480),25715997,132222549,679250148,1051459485,536474345,39301323]⟩,⟨[fr614,fr92,fr2,fr3,fr13,fr38,fr74,fr350,fr166,fr182,fr184,fr185,fr139,fr492,fr188,fr39,fr173,fr365],[6,346207506,7394087010,505146306,600,2338072932,2889013294,262008820,2723536419,1191496395,6950107874,(-202194960),51431994,264445098,1358500296,2102918970,1750940656,78602646]⟩,⟨[fr614,fr92,fr37,fr15,fr3,fr13,fr38,fr74,fr350,fr337,fr184,fr185,fr139,fr492,fr188,fr39,fr366,fr367],[1,57701251,2135525191,172173295,84191051,100,389678822,1915534194,1045518699,2750211683,1857041499,(-33699160),8571999,44074183,357421126,350486495,517348824,26200882]⟩,⟨[fr614,fr92,fr37,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr312,fr339,fr337,fr212,fr213,fr139,fr492,fr214],[15,865518765,26702209123,2559948284,2958104999,12665658724,1203072173,1500,393013230,587884905,3896788220,5099860393,(-8996648613),(-9744407491),168495800,128579985,661112745,1720281693]⟩,⟨[fr614,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr312,fr350,fr339,fr166,fr212,fr213,fr139,fr492,fr215,fr14],[144,237017868016,96744426216,45871675062,7999766862,14400,3772927008,5643695088,37409166912,16761121780,12874198428,32534735346,12144854336,1617559680,1234367856,6346682352,(-3302389419),8308980144]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr13,fr316,fr38,fr312,fr74,fr350,fr337,fr166,fr212,fr213,fr139,fr492,fr216],[3,173103753,3908686076,742430403,252573153,300,78602646,117576981,700972990,1413423067,923036751,2146739909,778921660,2251110761,33699160,25715997,132222549,443442210]⟩,⟨[fr614,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr312,fr350,fr339,fr337,fr166,fr217,fr218,fr139,fr492],[24,1384830024,40236842318,13922478090,9846872123,1333294477,2400,628821168,940615848,6234861152,2426588139,3246496211,(-2201592946),4321659418,372128312,808779840,205727976,1057780392]⟩]
private theorem frk39:FQ.allOk 17 frc39=true:=by decide +kernel
@[reducible] private noncomputable def frc40:List FQ.C:=[⟨[fr308,fr1,fr37,fr2,fr15,fr311,fr289,fr13,fr5,fr6,fr312,fr73,fr277,fr91,fr14,fr318,fr319,fr320,fr321],[5,75000000100,6880079415,2407094693,1282549996,1575786927,84969105,75000000000,125171890,836109180,998854945,3206824184,(-1729887830),2152718909,5852665,262680595,643660468,125667460,643660468]⟩,⟨[fr308,fr1,fr37,fr2,fr15,fr311,fr289,fr13,fr5,fr6,fr312,fr73,fr277,fr91,fr323,fr324,fr42,fr325,fr321],[5,75000000100,6880079415,2407094693,1282549996,1575786927,84969105,75000000000,125171890,836109180,998854945,3206824184,(-1729887830),2152718909,643660468,5852665,262680595,125667460,643660468]⟩,⟨[fr308,fr1,fr37,fr2,fr15,fr311,fr289,fr13,fr5,fr6,fr312,fr73,fr277,fr91,fr326,fr324,fr327,fr328,fr321],[5,75000000100,6880079415,2407094693,1282549996,1575786927,84969105,75000000000,125171890,836109180,998854945,3206824184,(-1729887830),2152718909,643660468,5852665,262680595,125667460,643660468]⟩,⟨[fr308,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr91,fr14,fr331,fr332,fr112,fr333,fr321],[5,6880079415,2492063798,1282549996,1575786927,779974810,864943915,75000000000,125171890,836109180,998854945,75000000100,1287774994,1875172,3977493,262680595,78206824284,125667460,643660468]⟩,⟨[fr368,fr1,fr69,fr2,fr289,fr12,fr5,fr6,fr398,fr27,fr307,fr395,fr92,fr317,fr151,fr135,fr375,fr399,fr400],[2,792680326,94360884,6208791290,234979416,6943246306,49357348,732358922,984556088,2712898776,19329674,(-546478809),9752032,68443626,570358264,1728356728,984556088,984556088,3697468904]⟩,⟨[fr408,fr92,fr309,fr2,fr16,fr289,fr13,fr6,fr409,fr7,fr410,fr63,fr72,fr73,fr74,fr411,fr310,fr76,fr412],[4,188721768,19504064,4014366041,972347438,469958832,13886492612,1348475836,84184445,7649411,84184445,3269930536,1585360652,4029491808,5509982197,4843417,38659348,2829370656,136887252]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr73,fr79,fr310,fr417,fr412],[30,1415413260,146280480,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,11890204890,24798386352,1041106551,289945110,18508878816,1026654390]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr73,fr79,fr310,fr417,fr414],[30,1415413260,146280480,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,11890204890,24798386352,1041106551,289945110,18508878816,1026654390]⟩,⟨[fr408,fr92,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr73,fr74,fr29,fr314,fr417,fr42,fr414,fr420],[48,2264661216,58453792454,53814957454,24784213146,30423719130,166637911344,1184576352,17576614128,13826853824,19024327824,115732628508,1730231070,9395441205,463912176,67641811278,234048768,1642647024,63379341954]⟩,⟨[fr408,fr1,fr92,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr71,fr73,fr29,fr314,fr417,fr42,fr414,fr136,fr424],[10,3963401630,471804420,13564494380,7561952938,2522571824,3697468904,34716231530,246786740,7015374056,1626409584,4302727154,636980627,96648370,6169626272,48760160,342218130,3661794610,6169626272]⟩,⟨[fr408,fr92,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr42,fr414,fr184,fr185],[30,1415413260,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,1910941881,289945110,18508878816,146280480,1026654390,(-24798386352),(-11890204890)]⟩,⟨[fr408,fr92,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr42,fr414,fr212,fr213],[30,1415413260,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,1910941881,289945110,18508878816,146280480,1026654390,(-20834984722),3963401630]⟩,⟨[fr408,fr92,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr42,fr414,fr217,fr218],[30,1415413260,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,1910941881,289945110,18508878816,146280480,1026654390,12908181462,11890204890]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr112,fr185,fr414],[30,1415413260,146280480,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,1910941881,289945110,18508878816,24798386352,(-11890204890),1026654390]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr212,fr213,fr414],[30,1415413260,146280480,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,1910941881,289945110,18508878816,(-20834984722),3963401630,1026654390]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr217,fr218,fr414],[30,1415413260,146280480,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,1910941881,289945110,18508878816,12908181462,11890204890,1026654390]⟩,⟨[fr408,fr92,fr309,fr2,fr289,fr13,fr409,fr38,fr71,fr410,fr72,fr73,fr74,fr83,fr221,fr87,fr315,fr61,fr414],[2,94360884,9752032,5084147578,234979416,6943246306,49357348,732358922,115566840,49357348,792680326,360225956,3118332852,1174850708,356076628,1576844264,19329674,399054483,68443626]⟩,⟨[fr408,fr92,fr309,fr2,fr289,fr13,fr409,fr38,fr71,fr410,fr72,fr73,fr74,fr83,fr221,fr87,fr88,fr317,fr414],[2,94360884,9752032,5084147578,234979416,6943246306,49357348,732358922,115566840,49357348,792680326,360225956,3118332852,1174850708,356076628,1576844264,341065461,19329674,68443626]⟩,⟨[fr408,fr92,fr309,fr2,fr289,fr13,fr409,fr38,fr71,fr410,fr72,fr73,fr74,fr83,fr221,fr87,fr90,fr314,fr414],[2,94360884,9752032,5084147578,234979416,6943246306,49357348,732358922,115566840,49357348,792680326,360225956,3118332852,1174850708,356076628,1576844264,341065461,19329674,68443626]⟩,⟨[fr408,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr14,fr318,fr319,fr320,fr434,fr430],[3,1189020489,1509033256,3594975685,139808920,492278044,10414869459,74036022,1098538383,395458326,3758668655,2560315058,(-469548502),141541326,14628048,1542406568,28994511,1542406568,102665439]⟩,⟨[fr408,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr14,fr318,fr320,fr434,fr319,fr430],[3,1189020489,1509033256,3594975685,139808920,492278044,10414869459,74036022,1098538383,395458326,3758668655,2560315058,(-469548502),141541326,14628048,28994511,1542406568,1542406568,102665439]⟩,⟨[fr408,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr323,fr324,fr42,fr325,fr434,fr431],[3,1189020489,1509033256,3594975685,139808920,492278044,10414869459,74036022,1098538383,395458326,3758668655,2560315058,(-469548502),1542406568,141541326,14628048,28994511,1542406568,102665439]⟩,⟨[fr408,fr1,fr37,fr2,fr3,fr4,fr13,fr5,fr38,fr71,fr73,fr74,fr277,fr324,fr42,fr325,fr434,fr323,fr431],[3,1189020489,1509033256,3594975685,139808920,492278044,10414869459,74036022,1098538383,395458326,3758668655,2560315058,(-469548502),141541326,14628048,28994511,1542406568,1542406568,102665439]⟩]
private theorem frk40:FQ.allOk 18 frc40=true:=by decide +kernel
@[reducible] private noncomputable def frc41:List FQ.C:=[⟨[fr408,fr1,fr37,fr2,fr289,fr13,fr5,fr38,fr277,fr107,fr324,fr327,fr328,fr434,fr444,fr432,fr445,fr151,fr39],[1,396340163,1356449438,391489849,117489708,3471623153,24678674,432089182,(-484701530),803652539,47180442,4876016,9664837,678228204,678228204,34221813,492278044,1641628520,65909721]⟩,⟨[fr408,fr1,fr2,fr3,fr4,fr13,fr5,fr6,fr73,fr74,fr277,fr326,fr324,fr327,fr328,fr434,fr432,fr223,fr135],[3,1189020489,5104008941,139808920,492278044,10414869459,74036022,1098538383,3758668655,4069348314,(-469548502),1542406568,141541326,14628048,28994511,1542406568,102665439,(-1113574930),2592535092]⟩,⟨[fr408,fr1,fr309,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr74,fr124,fr462,fr59,fr14,fr338,fr414],[6,2378040978,29256096,25792365460,4086063767,5738832558,6443770806,20829738918,148072044,2197076766,1728356728,6806925756,8138696628,10563223659,(-5814420495),2494833108,283082652,57989022,205330878]⟩,⟨[fr408,fr1,fr92,fr309,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr462,fr130,fr340,fr431],[30,11890204890,1415413260,146280480,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,12908181462,(-18508878816),1910941881,289945110,1026654390]⟩,⟨[fr408,fr1,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr462,fr138,fr14,fr318,fr342,fr432],[30,11890204890,40693483140,22685858814,3762554888,9867095176,7567715472,11092406712,104148694590,740360220,10985383830,8641783640,12908181462,(-18508878816),1910941881,1415413260,146280480,289945110,1026654390]⟩,⟨[fr408,fr1,fr92,fr2,fr3,fr13,fr5,fr6,fr467,fr462,fr107,fr147,fr42,fr349,fr430,fr149,fr135,fr150,fr151],[2,792680326,94360884,1761759754,749576672,6943246306,49357348,732358922,492278044,(-492278044),622748990,3788257,9752032,19329674,68443626,4441255604,1728356728,3205176920,1314144864]⟩,⟨[fr408,fr1,fr92,fr15,fr3,fr4,fr13,fr5,fr57,fr73,fr74,fr462,fr147,fr42,fr349,fr430,fr136,fr424,fr162],[8,3170721304,377443536,32085344976,7651776744,8591694408,27772985224,197429392,6913426912,9075901008,10851595504,(-7752560660),(-194630409),39008128,77318696,273774504,2929435688,7752560660,14084298212]⟩,⟨[fr408,fr1,fr92,fr37,fr2,fr289,fr13,fr5,fr71,fr73,fr462,fr147,fr42,fr349,fr430,fr163,fr136,fr424,fr164],[1,396340163,47180442,1356449438,1747946257,117489708,3471623153,24678674,1641628520,60525825,(-432089182),109916424,4876016,9664837,34221813,777450156,366179461,432089182,924367226]⟩,⟨[fr408,fr1,fr309,fr37,fr2,fr416,fr289,fr13,fr409,fr410,fr74,fr468,fr462,fr107,fr167,fr14,fr317,fr447,fr414],[54,21402368802,263304864,37948497270,56702362129,5712597958,6344444232,187467650262,234110013,11893415942,76754524138,35727949828,95304637512,91094712818,(-17997074511),2547743868,521901198,1098538383,1847977902]⟩,⟨[fr408,fr1,fr309,fr15,fr416,fr289,fr13,fr38,fr74,fr468,fr166,fr107,fr167,fr14,fr317,fr39,fr469,fr414,fr170],[8,3170721304,39008128,19418616107,3942283091,939917664,27772985224,3456713456,1004395499,985045377,7886812192,2489038804,(-1956550020),377443536,77318696,527277768,98714696,273774504,10832245382]⟩,⟨[fr408,fr1,fr309,fr2,fr289,fr13,fr38,fr74,fr462,fr107,fr167,fr14,fr317,fr39,fr470,fr469,fr414,fr172,fr471],[10,3963401630,48760160,21736762848,1174897080,34716231530,4320891820,16416285200,9698881245,27434287880,(-4106750235),471804420,96648370,659097210,6803884835,289499641,342218130,9655675655,332212542]⟩,⟨[fr408,fr1,fr309,fr37,fr2,fr289,fr13,fr38,fr74,fr462,fr107,fr167,fr14,fr317,fr39,fr470,fr414,fr172,fr472],[2,792680326,9752032,1157998564,6779149554,234979416,6943246306,864178364,3283257040,492278044,2591861166,(-242350765),94360884,19329674,131819442,492278044,68443626,2220634772,49357348]⟩,⟨[fr408,fr1,fr309,fr2,fr416,fr289,fr13,fr38,fr468,fr462,fr107,fr167,fr14,fr317,fr39,fr173,fr473,fr414,fr151],[18,7134122934,87768288,19794650926,3335443956,2114814744,62489216754,7777605276,9248004456,22187488752,21848705382,(-4402237545),849247956,173967066,1186374978,8259923900,222108066,615992634,42251398580]⟩,⟨[fr408,fr1,fr309,fr37,fr15,fr289,fr13,fr38,fr74,fr468,fr462,fr107,fr167,fr14,fr317,fr39,fr474,fr475,fr414],[2,792680326,9752032,4268846434,426131478,234979416,6943246306,864178364,3709388518,2056258908,5180780216,3743829878,(-735924245),94360884,19329674,131819442,1234783248,49357348,68443626]⟩,⟨[fr408,fr1,fr92,fr309,fr37,fr2,fr416,fr289,fr13,fr409,fr410,fr74,fr468,fr462,fr107,fr90,fr351,fr447,fr414],[54,21402368802,2547743868,263304864,37948497270,56702362129,5712597958,6344444232,187467650262,234110013,11893415942,76754524138,35727949828,95304637512,91094712818,17997074511,521901198,1098538383,1847977902]⟩,⟨[fr408,fr1,fr92,fr309,fr37,fr2,fr15,fr289,fr13,fr38,fr462,fr166,fr107,fr90,fr351,fr39,fr470,fr469,fr414],[6,2378040978,283082652,29256096,7648563568,3183681814,6928160096,704938248,20829738918,2592535092,1230493280,4194482804,7282901794,1467412515,57989022,395458326,490133060,74036022,205330878]⟩,⟨[fr408,fr1,fr92,fr309,fr2,fr289,fr13,fr38,fr74,fr468,fr166,fr182,fr107,fr90,fr351,fr39,fr173,fr473,fr414],[6,2378040978,283082652,29256096,7311457836,704938248,20829738918,2592535092,1027907930,246786740,3085662684,862033380,7282901794,1467412515,57989022,395458326,2040067106,74036022,205330878]⟩,⟨[fr408,fr1,fr92,fr309,fr37,fr15,fr289,fr13,fr38,fr74,fr468,fr462,fr107,fr90,fr351,fr39,fr474,fr475,fr414],[2,792680326,94360884,9752032,4268846434,426131478,234979416,6943246306,864178364,3709388518,2056258908,5180780216,3743829878,735924245,19329674,131819442,1234783248,49357348,68443626]⟩,⟨[fr408,fr1,fr92,fr309,fr37,fr2,fr416,fr289,fr13,fr409,fr410,fr74,fr468,fr462,fr107,fr314,fr183,fr447,fr414],[54,21402368802,2547743868,263304864,37948497270,56702362129,5712597958,6344444232,187467650262,234110013,11893415942,76754524138,35727949828,95304637512,91094712818,521901198,17997074511,1098538383,1847977902]⟩,⟨[fr408,fr1,fr92,fr309,fr2,fr416,fr289,fr13,fr38,fr74,fr462,fr166,fr107,fr314,fr183,fr39,fr470,fr469,fr414],[30,11890204890,1415413260,146280480,54161226910,14576723664,3524691240,104148694590,12962675460,23666094176,6152466400,6395690356,36414508970,289945110,7337062575,1977291630,17027388964,370180110,1026654390]⟩,⟨[fr408,fr1,fr92,fr309,fr2,fr289,fr13,fr38,fr74,fr468,fr166,fr182,fr107,fr314,fr183,fr39,fr173,fr473,fr414],[6,2378040978,283082652,29256096,7311457836,704938248,20829738918,2592535092,1027907930,246786740,3085662684,862033380,7282901794,57989022,1467412515,395458326,2040067106,74036022,205330878]⟩,⟨[fr408,fr1,fr92,fr309,fr37,fr15,fr289,fr13,fr38,fr74,fr468,fr462,fr107,fr314,fr183,fr39,fr474,fr475,fr414],[2,792680326,94360884,9752032,4268846434,426131478,234979416,6943246306,864178364,3709388518,2056258908,5180780216,3743829878,19329674,735924245,131819442,1234783248,49357348,68443626]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr74,fr468,fr462,fr184,fr185,fr342,fr477],[6,283082652,29256096,8061911882,5633125512,749166342,1454104590,20829738918,148072044,2197076766,4773691977,3319587387,713765373,636980627,(-1408645506),(-2921339264),(-2378040978),57989022,205330878]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr74,fr468,fr462,fr212,fr213,fr342,fr477],[6,283082652,29256096,8061911882,5633125512,749166342,1454104590,20829738918,148072044,2197076766,4773691977,3319587387,713765373,636980627,(-1408645506),(-2128658938),792680326,57989022,205330878]⟩,⟨[fr408,fr92,fr309,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr74,fr468,fr462,fr217,fr218,fr342,fr477],[6,283082652,29256096,8061911882,5633125512,749166342,1454104590,20829738918,148072044,2197076766,4773691977,3319587387,713765373,636980627,(-1408645506),543298286,2378040978,57989022,205330878]⟩]
private theorem frk41:FQ.allOk 18 frc41=true:=by decide +kernel
@[reducible] private noncomputable def frc42:List FQ.C:=[⟨[fr480,fr1,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr14,fr94,fr321,fr319,fr317],[12,367786392,13308086748,6581022372,2370020816,3900546820,2390954502,2244081042,120000,301654944,2561791536,2922159728,7219745160,2634852870,619794372,115812576,1705676637,1705676637,484045536]⟩,⟨[fr480,fr1,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr100,fr321,fr323,fr349],[12,367786392,13308086748,6581022372,2370020816,3900546820,2390954502,2244081042,120000,301654944,2561791536,2922159728,7219745160,2634852870,619794372,115812576,1705676637,1705676637,484045536]⟩,⟨[fr480,fr1,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr104,fr321,fr326,fr349],[12,367786392,13308086748,6581022372,2370020816,3900546820,2390954502,2244081042,120000,301654944,2561791536,2922159728,7219745160,2634852870,619794372,115812576,1705676637,1705676637,484045536]⟩,⟨[fr480,fr1,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr104,fr321,fr444,fr349],[12,367786392,13308086748,6581022372,2370020816,3900546820,2390954502,2244081042,120000,301654944,2561791536,2922159728,397038612,2634852870,619794372,115812576,1705676637,1705676637,484045536]⟩,⟨[fr480,fr1,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr326,fr324,fr104,fr321,fr349],[12,367786392,13308086748,6581022372,2370020816,3900546820,2390954502,2244081042,120000,301654944,2561791536,2922159728,7219745160,2634852870,1705676637,619794372,115812576,1705676637,484045536]⟩,⟨[fr480,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr8,fr91,fr225,fr331,fr107,fr104,fr321,fr482],[2,61297732,1333506400,936250514,398492417,374013507,20000,50275824,426965256,663016938,413196248,884508058,197834975,322027792,103299062,244552160,19302096,103299062,80674256]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr72,fr91,fr334,fr112,fr489,fr488,fr322,fr483,fr434],[6,6654043374,1016275670,1195477251,1122040521,60000,150827472,3003092432,1280895768,4824540488,183893196,180308677,309897186,841705572,242022768,57906288,2669075531,1875132809,173718864]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr8,fr72,fr91,fr225,fr112,fr489,fr488,fr440,fr491,fr434],[6,3728162556,3428545914,1195477251,1122040521,60000,150827472,552216381,728679387,2925880818,183893196,180308677,2412270244,841705572,242022768,57906288,309897186,484045536,173718864]⟩,⟨[fr542,fr1,fr69,fr34,fr2,fr3,fr12,fr5,fr6,fr398,fr307,fr395,fr92,fr317,fr151,fr135,fr375,fr399,fr400],[4,943111152,205018292,5519842040,7099522968,13066480,534887996,100424596,896176168,2560737496,27352272,(-1280368745),178197532,89141332,6680799508,2959132624,2560737496,2560737496,8080607616]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr72,fr73,fr79,fr310,fr417,fr412],[20,1025091460,890987660,22477674140,11255791992,10356568292,8145940016,8080607616,2674439980,502122980,4480880840,19518742984,11438135368,4715555760,12902205416,839381953,136761360,11438135368,445706660]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr15,fr3,fr4,fr13,fr5,fr7,fr38,fr410,fr72,fr73,fr79,fr310,fr417,fr414],[20,1025091460,890987660,22477674140,11255791992,10356568292,8145940016,8080607616,2674439980,502122980,28480504664,4480880840,11438135368,4715555760,12902205416,839381953,136761360,11438135368,445706660]⟩,⟨[fr544,fr92,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr73,fr29,fr314,fr417,fr42,fr414],[60,3075274380,67433022420,33767375976,11550961892,19518742984,24437820048,24241822848,8023319940,1506368940,13442642520,14795663120,14146667280,38706616248,3748998099,410284080,34314406104,2672962980,1337119980]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr112,fr185,fr414],[60,3075274380,2672962980,67433022420,33767375976,11550961892,19518742984,24437820048,24241822848,8023319940,1506368940,13442642520,14795663120,3748998099,410284080,34314406104,38706616248,(-14146667280),1337119980]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr212,fr213,fr414],[60,3075274380,2672962980,67433022420,33767375976,11550961892,19518742984,24437820048,24241822848,8023319940,1506368940,13442642520,14795663120,3748998099,410284080,34314406104,(-33991060488),4715555760,1337119980]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr29,fr314,fr417,fr217,fr218,fr414],[60,3075274380,2672962980,67433022420,33767375976,11550961892,19518742984,24437820048,24241822848,8023319940,1506368940,13442642520,14795663120,3748998099,410284080,34314406104,24559948968,14146667280,1337119980]⟩,⟨[fr544,fr1,fr309,fr34,fr2,fr3,fr13,fr5,fr57,fr73,fr82,fr84,fr315,fr14,fr414,fr417,fr151,fr136,fr424],[28,6601778064,1247382724,23388136180,17374230312,8172072976,3744215972,702972172,20713928368,8229066472,8080607616,440986789,191465904,1435128044,623989324,14397267992,14443166092,6273233176,14397267992]⟩,⟨[fr544,fr309,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr315,fr59,fr14,fr414,fr417,fr184,fr185],[60,2672962980,67433022420,33767375976,2589200212,28480504664,24437820048,24241822848,8023319940,1506368940,13442642520,5833901440,410284080,2518145859,3075274380,1337119980,34314406104,(-38706616248),(-14146667280)]⟩]
private theorem frk42:FQ.allOk 18 frc42=true:=by decide +kernel
@[reducible] private noncomputable def frc43:List FQ.C:=[⟨[fr544,fr309,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr315,fr59,fr14,fr414,fr417,fr212,fr213],[60,2672962980,67433022420,33767375976,2589200212,28480504664,24437820048,24241822848,8023319940,1506368940,13442642520,5833901440,410284080,2518145859,3075274380,1337119980,34314406104,(-33991060488),4715555760]⟩,⟨[fr544,fr309,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr315,fr59,fr14,fr414,fr417,fr217,fr218],[60,2672962980,67433022420,33767375976,2589200212,28480504664,24437820048,24241822848,8023319940,1506368940,13442642520,5833901440,410284080,2518145859,3075274380,1337119980,34314406104,24559948968,14146667280]⟩,⟨[fr544,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr315,fr59,fr14,fr414,fr417,fr223,fr555,fr135,fr184,fr185],[20,890987660,22477674140,11255791992,8145940016,8080607616,2674439980,502122980,4480880840,136761360,839381953,1025091460,445706660,11438135368,1081567076,(-11438135368),14795663120,(-12902205416),(-4715555760)]⟩,⟨[fr544,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr315,fr59,fr14,fr414,fr417,fr223,fr555,fr135,fr212,fr213],[20,890987660,22477674140,11255791992,8145940016,8080607616,2674439980,502122980,4480880840,136761360,839381953,1025091460,445706660,11438135368,1081567076,(-11438135368),14795663120,(-11330353496),1571851920]⟩,⟨[fr544,fr309,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr315,fr59,fr14,fr414,fr417,fr223,fr555,fr135,fr217,fr218],[20,890987660,22477674140,11255791992,8145940016,8080607616,2674439980,502122980,4480880840,136761360,839381953,1025091460,445706660,11438135368,1081567076,(-11438135368),14795663120,8186649656,4715555760]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr16,fr3,fr13,fr409,fr38,fr71,fr410,fr72,fr83,fr221,fr87,fr315,fr61,fr414],[4,205018292,178197532,3832489056,9701228904,5714868412,13066480,534887996,100424596,896176168,865506500,100424596,943111152,1994813064,562621176,3765832648,27352272,841033563,89141332]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr16,fr3,fr13,fr6,fr409,fr71,fr410,fr72,fr83,fr221,fr87,fr88,fr317,fr414],[4,205018292,178197532,3832489056,7908876568,3922516076,13066480,534887996,896176168,100424596,2657858836,100424596,943111152,1994813064,562621176,3765832648,758976747,27352272,89141332]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr16,fr3,fr13,fr6,fr409,fr71,fr410,fr72,fr83,fr221,fr87,fr90,fr314,fr414],[4,205018292,178197532,3832489056,7908876568,3922516076,13066480,534887996,896176168,100424596,2657858836,100424596,943111152,1994813064,562621176,3765832648,758976747,27352272,89141332]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr277,fr14,fr318,fr319,fr320,fr434,fr430],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,1574776919,672132126,2449862135,3515624522,(-394013917),153763719,133648149,1429766921,20514204,1429766921,66855999]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr277,fr14,fr318,fr320,fr434,fr319,fr430],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,1574776919,672132126,2449862135,3515624522,(-394013917),153763719,133648149,20514204,1429766921,1429766921,66855999]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr277,fr323,fr324,fr42,fr325,fr434,fr431],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,1574776919,672132126,2449862135,3515624522,(-394013917),1429766921,153763719,133648149,20514204,1429766921,66855999]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr73,fr277,fr324,fr42,fr325,fr434,fr323,fr431],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,1574776919,672132126,2449862135,3515624522,(-394013917),153763719,133648149,20514204,1429766921,1429766921,66855999]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr277,fr107,fr324,fr327,fr328,fr434,fr444,fr432],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,1574776919,672132126,2449862135,(-394013917),2203443162,153763719,133648149,20514204,1429766921,1429766921,66855999]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr277,fr107,fr329,fr330,fr328,fr434,fr433,fr151,fr444],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,875085216,672132126,(-394013917),2203443162,153763719,133648149,20514204,1429766921,66855999,2449862135,1429766921]⟩,⟨[fr544,fr1,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr277,fr107,fr329,fr330,fr328,fr434,fr433,fr223,fr135,fr444],[3,707333364,3371651121,544555262,649984234,640184374,401165997,75318447,672132126,(-394013917),2203443162,153763719,133648149,20514204,1429766921,66855999,2449862135,2219349468,1429766921]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr410,fr73,fr467,fr462,fr130,fr340,fr431],[20,4715555760,1025091460,890987660,14397066524,3175184376,2275960676,16226547632,2674439980,502122980,2119340908,2361539932,3357527752,8186649656,8080607616,(-11438135368),1249666033,136761360,445706660]⟩]
private theorem frk43:FQ.allOk 18 frc43=true:=by decide +kernel
@[reducible] private noncomputable def frc44:List FQ.C:=[⟨[fr544,fr1,fr34,fr2,fr15,fr3,fr13,fr5,fr6,fr38,fr410,fr73,fr467,fr462,fr138,fr14,fr318,fr342,fr432],[20,4715555760,14397066524,3175184376,2275960676,16226547632,2674439980,502122980,2119340908,2361539932,3357527752,8186649656,8080607616,(-11438135368),1249666033,1025091460,890987660,136761360,445706660]⟩,⟨[fr544,fr1,fr92,fr34,fr2,fr3,fr4,fr13,fr5,fr57,fr73,fr462,fr147,fr42,fr349,fr430,fr151,fr136,fr424],[20,4715555760,1025091460,22477674140,11255791992,8145940016,8080607616,2674439980,502122980,14795663120,8186649656,(-11438135368),1249666033,890987660,136761360,445706660,1081567076,4480880840,11438135368]⟩,⟨[fr544,fr1,fr92,fr2,fr3,fr13,fr6,fr409,fr74,fr462,fr107,fr147,fr42,fr349,fr430,fr223,fr555,fr135,fr159],[4,943111152,205018292,9680349796,13066480,534887996,896176168,100424596,5693989304,3765832648,10469589512,(-758976747),178197532,27352272,89141332,986810204,3665408052,2959132624,10089099536]⟩,⟨[fr544,fr1,fr309,fr34,fr3,fr13,fr409,fr71,fr410,fr74,fr468,fr462,fr166,fr107,fr167,fr14,fr317,fr447,fr414],[324,76392003312,14434000092,271907810112,1058384880,43325927676,4101599520,49601589384,49920075200,76349233388,144314181044,407288031232,91318465544,475291199784,(-93739458555),16606481652,2215534032,4032792756,7220447892]⟩,⟨[fr544,fr1,fr309,fr15,fr16,fr3,fr13,fr38,fr74,fr462,fr107,fr167,fr14,fr317,fr39,fr562,fr469,fr414,fr227],[20,4715555760,890987660,319140538204,165039116924,65332400,2674439980,7397831560,117511054500,112389378040,239468377160,(-45185651495),1025091460,136761360,2916950720,69994364320,4239501372,445706660,7976879764]⟩,⟨[fr544,fr1,fr309,fr416,fr3,fr13,fr38,fr468,fr462,fr107,fr167,fr14,fr317,fr39,fr562,fr469,fr414,fr151,fr46],[36,8488000368,1603777788,17239044704,117598320,4813991964,13316096808,6691594588,24238955312,48152850216,(-9542254815),1845164628,246170448,5250511296,16884109432,451910682,802271988,43243086140,8927544560]⟩,⟨[fr544,fr1,fr309,fr34,fr15,fr416,fr3,fr13,fr38,fr462,fr166,fr107,fr167,fr14,fr317,fr39,fr414,fr228,fr229],[4,943111152,178197532,4495534828,4093343980,132798376,13066480,534887996,1479566312,(-132798376),2693535872,2672327464,(-558127555),205018292,27352272,583390144,89141332,100424596,4405987096]⟩,⟨[fr544,fr1,fr309,fr34,fr2,fr3,fr13,fr6,fr462,fr166,fr107,fr167,fr14,fr317,fr469,fr414,fr223,fr555,fr135],[12,2829333456,534592596,13486604484,4882719820,39199440,1604663988,2688528504,3618588712,10089099536,16050950072,(-3180751605),615054876,82056816,150636894,267423996,(-20313999620),2112219772,8877397872]⟩,⟨[fr544,fr1,fr309,fr34,fr2,fr3,fr13,fr38,fr468,fr182,fr107,fr167,fr14,fr317,fr39,fr473,fr151,fr414,fr172],[60,14146667280,2672962980,30628897376,13852500240,195997200,8023319940,22193494680,2510614900,16720426128,100908108152,(-15903758025),3075274380,410284080,8750852160,753184470,115275682020,1337119980,30980036688]⟩,⟨[fr544,fr1,fr309,fr15,fr16,fr3,fr13,fr38,fr74,fr468,fr462,fr107,fr167,fr14,fr317,fr39,fr474,fr475,fr414],[12,2829333456,534592596,967372932,4586900824,39199440,1604663988,4438698936,16422870632,11993863604,31623299760,24084917752,(-4687120545),615054876,82056816,1750170432,5864659992,301273788,267423996]⟩,⟨[fr544,fr1,fr309,fr34,fr15,fr3,fr13,fr38,fr74,fr468,fr462,fr107,fr167,fr14,fr317,fr39,fr474,fr475,fr414],[12,2829333456,534592596,4586900824,967372932,39199440,1604663988,4438698936,21009771456,11993863604,31623299760,24084917752,(-4687120545),615054876,82056816,1750170432,5864659992,301273788,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr3,fr13,fr409,fr71,fr410,fr74,fr468,fr462,fr166,fr107,fr90,fr351,fr447,fr414],[324,76392003312,16606481652,14434000092,271907810112,1058384880,43325927676,4101599520,49601589384,49920075200,76349233388,144314181044,407288031232,91318465544,475291199784,93739458555,2215534032,4032792756,7220447892]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr15,fr416,fr3,fr13,fr38,fr462,fr166,fr107,fr90,fr351,fr39,fr562,fr469,fr414],[12,2829333456,615054876,534592596,3721164844,5665840160,2770500048,39199440,1604663988,4438698936,3618588712,5206379716,16050950072,3180751605,82056816,1750170432,4882719820,150636894,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr2,fr416,fr3,fr13,fr38,fr468,fr462,fr107,fr90,fr351,fr39,fr473,fr151,fr414],[12,2829333456,615054876,534592596,12961161536,1344538992,1425961056,39199440,1604663988,4438698936,6550918708,16720426128,16050950072,3180751605,82056816,1750170432,150636894,23055136404,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr15,fr3,fr13,fr38,fr74,fr468,fr462,fr107,fr90,fr351,fr39,fr474,fr475,fr414],[12,2829333456,615054876,534592596,4586900824,967372932,39199440,1604663988,4438698936,21009771456,11993863604,31623299760,24084917752,4687120545,82056816,1750170432,5864659992,301273788,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr15,fr16,fr3,fr13,fr38,fr74,fr468,fr462,fr107,fr90,fr351,fr39,fr474,fr475,fr414],[12,2829333456,615054876,534592596,967372932,4586900824,39199440,1604663988,4438698936,16422870632,11993863604,31623299760,24084917752,4687120545,82056816,1750170432,5864659992,301273788,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr16,fr3,fr13,fr409,fr71,fr410,fr468,fr462,fr166,fr107,fr314,fr183,fr447,fr414],[324,76392003312,16606481652,14434000092,195558576724,76349233388,1058384880,43325927676,4101599520,49601589384,49920075200,144314181044,407288031232,91318465544,475291199784,2215534032,93739458555,4032792756,7220447892]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr15,fr416,fr3,fr13,fr38,fr462,fr166,fr107,fr314,fr183,fr39,fr562,fr469,fr414],[12,2829333456,615054876,534592596,3721164844,5665840160,2770500048,39199440,1604663988,4438698936,3618588712,5206379716,16050950072,82056816,3180751605,1750170432,4882719820,150636894,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr2,fr416,fr3,fr13,fr38,fr468,fr462,fr107,fr314,fr183,fr39,fr473,fr151,fr414],[12,2829333456,615054876,534592596,12961161536,1344538992,1425961056,39199440,1604663988,4438698936,6550918708,16720426128,16050950072,82056816,3180751605,1750170432,150636894,23055136404,267423996]⟩,⟨[fr544,fr1,fr92,fr309,fr34,fr15,fr3,fr13,fr38,fr74,fr468,fr462,fr107,fr314,fr183,fr39,fr474,fr475,fr414],[12,2829333456,615054876,534592596,4586900824,967372932,39199440,1604663988,4438698936,21009771456,11993863604,31623299760,24084917752,82056816,4687120545,1750170432,5864659992,301273788,267423996]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr3,fr13,fr5,fr6,fr38,fr410,fr468,fr467,fr462,fr166,fr184,fr185,fr342,fr477],[42,2152692066,1871074086,33050116390,16482293664,23578555350,5616323958,1054458258,5474798211,3935051553,7733596482,2432320649,11720678655,(-12157313190),3883020933,(-13098371804),(-9902667096),287198856,935983986]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr3,fr13,fr5,fr6,fr38,fr410,fr468,fr467,fr462,fr166,fr212,fr213,fr342,fr477],[42,2152692066,1871074086,33050116390,16482293664,23578555350,5616323958,1054458258,5474798211,3935051553,7733596482,2432320649,11720678655,(-12157313190),3883020933,(-9797482772),3300889032,287198856,935983986]⟩,⟨[fr544,fr92,fr309,fr34,fr2,fr3,fr13,fr5,fr6,fr38,fr410,fr468,fr467,fr462,fr166,fr217,fr218,fr342,fr477],[42,2152692066,1871074086,33050116390,16482293664,23578555350,5616323958,1054458258,5474798211,3935051553,7733596482,2432320649,11720678655,(-12157313190),3883020933,3195704708,9902667096,287198856,935983986]⟩,⟨[fr570,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr14,fr94,fr321,fr319,fr317],[10,376605260,14446287360,5064547442,1846226224,3429287148,2867011265,1795404845,1000,262821940,393139410,2700038380,6441925836,2363131071,574116690,289162630,1532331382,1532331382,152975800]⟩,⟨[fr570,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr100,fr321,fr323,fr349],[10,376605260,14446287360,5064547442,1846226224,3429287148,2867011265,1795404845,1000,262821940,393139410,2700038380,6441925836,2363131071,574116690,289162630,1532331382,1532331382,152975800]⟩]
private theorem frk44:FQ.allOk 18 frc44=true:=by decide +kernel
@[reducible] private noncomputable def frc45:List FQ.C:=[⟨[fr570,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr104,fr321,fr326,fr349],[10,376605260,14446287360,5064547442,1846226224,3429287148,2867011265,1795404845,1000,262821940,393139410,2700038380,6441925836,2363131071,574116690,289162630,1532331382,1532331382,152975800]⟩,⟨[fr570,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr104,fr321,fr444,fr349],[10,376605260,14446287360,5064547442,1846226224,3429287148,2867011265,1795404845,1000,262821940,393139410,2700038380,312600308,2363131071,574116690,289162630,1532331382,1532331382,152975800]⟩,⟨[fr570,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr326,fr324,fr104,fr321,fr349],[10,376605260,14446287360,5064547442,1846226224,3429287148,2867011265,1795404845,1000,262821940,393139410,2700038380,6441925836,2363131071,1532331382,574116690,289162630,1532331382,152975800]⟩,⟨[fr570,fr1,fr37,fr2,fr311,fr3,fr4,fr13,fr5,fr6,fr7,fr106,fr74,fr91,fr331,fr107,fr104,fr321,fr482],[6,225963156,5089198108,5084159266,1377880056,1720206759,1077242907,600,157693164,235883646,2805648452,3832858768,3578574308,651306889,344470014,734275020,173497578,344470014,91785480]⟩,⟨[fr570,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr74,fr91,fr334,fr112,fr489,fr488,fr322,fr483,fr434],[6,3252024700,6002745970,1720206759,1077242907,600,157693164,4388301792,235883646,225963156,5415747716,192013537,344470014,930062856,91785480,173497578,2544170030,2016129056,520492734]⟩,⟨[fr570,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr8,fr72,fr74,fr91,fr112,fr489,fr488,fr322,fr440,fr434],[6,7973222840,6002745970,1720206759,1077242907,600,157693164,166448174,69435472,4721198140,225963156,5415747716,192013537,930062856,91785480,173497578,183570960,344470014,520492734]⟩,⟨[fr614,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr14,fr94,fr321,fr319,fr317],[60,2021949600,86409394920,30639234708,11832419996,20399441572,16500939780,11449476720,6000,1572052920,2351539620,15587152880,37629663564,13762253544,3462075060,514319940,8996648613,8996648613,2644450980]⟩,⟨[fr614,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr100,fr321,fr323,fr349],[60,2021949600,86409394920,30639234708,11832419996,20399441572,16500939780,11449476720,6000,1572052920,2351539620,15587152880,37629663564,13762253544,3462075060,514319940,8996648613,8996648613,2644450980]⟩,⟨[fr614,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr104,fr321,fr326,fr349],[60,2021949600,86409394920,30639234708,11832419996,20399441572,16500939780,11449476720,6000,1572052920,2351539620,15587152880,37629663564,13762253544,3462075060,514319940,8996648613,8996648613,2644450980]⟩,⟨[fr614,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr324,fr104,fr321,fr444,fr349],[60,2021949600,86409394920,30639234708,11832419996,20399441572,16500939780,11449476720,6000,1572052920,2351539620,15587152880,1643069112,13762253544,3462075060,514319940,8996648613,8996648613,2644450980]⟩,⟨[fr614,fr1,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr73,fr91,fr326,fr324,fr104,fr321,fr349],[60,2021949600,86409394920,30639234708,11832419996,20399441572,16500939780,11449476720,6000,1572052920,2351539620,15587152880,37629663564,13762253544,8996648613,3462075060,514319940,8996648613,2644450980]⟩]
private theorem frk45:FQ.allOk 18 frc45=true:=by decide +kernel
@[reducible] private noncomputable def frc46:List FQ.C:=[⟨[fr614,fr1,fr37,fr2,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr8,fr74,fr91,fr331,fr107,fr104,fr321,fr482],[3,101097480,4666109699,2293236493,528009985,825046989,572473836,300,78602646,117576981,164405027,1844857851,1499217898,319141107,173103753,332346243,25715997,173103753,132222549]⟩,⟨[fr614,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr74,fr91,fr334,fr112,fr489,fr488,fr322,fr483,fr434],[6,3467253610,5838503056,1650093978,1144947672,600,157205292,4205837940,235153962,202194960,5173685882,176672206,346207506,885417162,264445098,51431994,2844586889,1969489187,154295982]⟩,⟨[fr614,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr106,fr72,fr74,fr91,fr112,fr489,fr488,fr322,fr440,fr434],[3,1733626805,2919251528,825046989,572473836,300,78602646,117576981,2293320454,2315696693,101097480,2586842941,88336103,442708581,132222549,25715997,264445098,173103753,77147991]⟩]
private theorem frk46:FQ.allOk 18 frc46=true:=by decide +kernel
@[reducible] private noncomputable def frc47:List FQ.C:=[⟨[fr408,fr1,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr91,fr14,fr318,fr320,fr428,fr429,fr430],[15,5945102445,20346741570,11342929407,1881277444,4933547588,1872915855,3635261475,52074347295,370180110,5492691915,4320891820,6454090731,1910941881,707706630,73140240,144972555,2313609852,2313609852,513327195]⟩,⟨[fr408,fr1,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr91,fr324,fr42,fr325,fr428,fr441,fr431],[15,5945102445,20346741570,11342929407,1881277444,4933547588,1872915855,3635261475,52074347295,370180110,5492691915,4320891820,6454090731,1910941881,707706630,73140240,144972555,2313609852,2313609852,513327195]⟩,⟨[fr408,fr1,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr91,fr324,fr327,fr328,fr428,fr442,fr432],[15,5945102445,20346741570,11342929407,1881277444,4933547588,1872915855,3635261475,52074347295,370180110,5492691915,4320891820,6454090731,1910941881,707706630,73140240,144972555,2313609852,2313609852,513327195]⟩,⟨[fr408,fr1,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr91,fr107,fr324,fr327,fr328,fr428,fr443,fr432],[15,5945102445,20346741570,11342929407,1881277444,4933547588,1872915855,3635261475,52074347295,370180110,5492691915,4320891820,1910941881,2800348677,707706630,73140240,144972555,2313609852,2313609852,513327195]⟩,⟨[fr408,fr1,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr73,fr91,fr442,fr324,fr327,fr328,fr428,fr432],[15,5945102445,20346741570,11342929407,1881277444,4933547588,1872915855,3635261475,52074347295,370180110,5492691915,4320891820,6454090731,1910941881,2313609852,707706630,73140240,144972555,2313609852,513327195]⟩,⟨[fr408,fr1,fr37,fr289,fr13,fr5,fr57,fr410,fr74,fr277,fr107,fr324,fr327,fr328,fr446,fr443,fr432,fr445,fr151,fr447],[18,7134122934,18646626031,2114814744,62489216754,78036671,6400724027,1830897305,7600361158,(-23371805980),14465745702,849247956,87768288,173967066,19531696892,19531696892,615992634,30831772452,20118054897,366179461]⟩,⟨[fr408,fr1,fr37,fr2,fr24,fr4,fr13,fr5,fr6,fr7,fr410,fr63,fr74,fr91,fr449,fr450,fr107,fr328,fr428,fr433],[3,1189020489,1572267298,5991877283,1793961862,352469124,10414869459,74036022,1098538383,30663738,624677496,749166342,2497081016,98312638,141541326,14628048,1161602625,28994511,156169374,102665439]⟩,⟨[fr408,fr37,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr72,fr74,fr277,fr331,fr332,fr112,fr458,fr456,fr434,fr444,fr446],[3,1113574930,3990434011,139808920,492278044,10414869459,74036022,395458326,1098538383,1189020489,2955773384,(-469548502),141541326,14628048,571998012,102665439,28994511,1455423035,1093922783,86983533]⟩,⟨[fr408,fr37,fr2,fr24,fr4,fr13,fr5,fr6,fr38,fr63,fr74,fr277,fr332,fr112,fr458,fr456,fr440,fr459,fr446,fr185],[1,184779750,2486838587,923679050,117489708,3471623153,24678674,3994739,362184722,139808920,1171669688,(-109913194),4876016,190666004,34221813,9664837,47180442,73319642,28994511,(-396340163)]⟩,⟨[fr408,fr37,fr2,fr24,fr4,fr13,fr5,fr6,fr38,fr63,fr74,fr277,fr332,fr458,fr456,fr440,fr459,fr446,fr212,fr213],[3,554339250,7460515761,2771037150,352469124,10414869459,74036022,11984217,1086554166,419426760,3515009064,(-329739582),14628048,102665439,28994511,141541326,219958926,86983533,(-175657849),396340163]⟩,⟨[fr408,fr37,fr2,fr276,fr289,fr4,fr13,fr5,fr38,fr63,fr72,fr74,fr225,fr332,fr451,fr333,fr446,fr440,fr434,fr218],[1,1079380118,1335685741,337729060,109913194,7576514,3471623153,24678674,366179461,131819442,205674159,277069320,667126572,4876016,34221813,9664837,68443626,47180442,33870527,190666004]⟩,⟨[fr480,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr91,fr14,fr331,fr112,fr484,fr485,fr321,fr486],[12,13308086748,6581022372,2370020816,3900546820,2390954502,2244081042,120000,301654944,2561791536,2922159728,367786392,2634852870,229646535,390147837,7587531552,484045536,115812576,1358238909,347437728]⟩,⟨[fr480,fr34,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr8,fr72,fr91,fr331,fr112,fr484,fr485,fr321,fr446],[18,19826531376,9400368786,2567502098,5189272654,3586431753,3366121563,180000,452482416,3842687304,4338040010,135598746,551679588,3716696919,929691558,12052429380,726068304,173718864,2381828166,521156592]⟩,⟨[fr480,fr34,fr2,fr16,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr72,fr91,fr331,fr112,fr487,fr488,fr446,fr443,fr321],[2,2218014458,872236386,103596896,398492417,374013507,20000,50275824,426965256,473384336,644821400,61297732,275043359,103299062,925389924,80674256,19302096,410246965,248898453,161205350]⟩,⟨[fr480,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr8,fr72,fr91,fr225,fr331,fr112,fr487,fr488,fr490,fr321],[2,1449318976,820437938,398492417,374013507,20000,50275824,426965256,1242079818,644821400,768695482,61297732,275043359,51798448,103299062,925389924,80674256,19302096,161348512,161205350]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr73,fr277,fr14,fr318,fr320,fr428,fr429,fr430],[30,7073333640,33716511210,16883687988,1294600106,14240252332,12218910024,12120911424,4011659970,753184470,6721321260,2916950720,12279974484,7497996198,1537637190,1336481490,205142040,4289300763,4289300763,668559990]⟩]
private theorem frk47:FQ.allOk 19 frc47=true:=by decide +kernel
@[reducible] private noncomputable def frc48:List FQ.C:=[⟨[fr544,fr1,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr73,fr277,fr324,fr42,fr325,fr428,fr441,fr431],[30,7073333640,33716511210,16883687988,1294600106,14240252332,12218910024,12120911424,4011659970,753184470,6721321260,2916950720,12279974484,7497996198,1537637190,1336481490,205142040,4289300763,4289300763,668559990]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr73,fr277,fr324,fr327,fr328,fr428,fr442,fr432],[30,7073333640,33716511210,16883687988,1294600106,14240252332,12218910024,12120911424,4011659970,753184470,6721321260,2916950720,12279974484,7497996198,1537637190,1336481490,205142040,4289300763,4289300763,668559990]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr277,fr107,fr324,fr327,fr328,fr428,fr443,fr432],[30,7073333640,33716511210,16883687988,1294600106,14240252332,12218910024,12120911424,4011659970,753184470,6721321260,2916950720,7497996198,4877228568,1537637190,1336481490,205142040,4289300763,4289300763,668559990]⟩,⟨[fr544,fr1,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr38,fr410,fr73,fr277,fr442,fr324,fr327,fr328,fr428,fr432],[30,7073333640,33716511210,16883687988,1294600106,14240252332,12218910024,12120911424,4011659970,753184470,6721321260,2916950720,12279974484,7497996198,4289300763,1537637190,1336481490,205142040,4289300763,668559990]⟩,⟨[fr544,fr1,fr34,fr2,fr416,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr8,fr73,fr277,fr449,fr450,fr328,fr428,fr433],[3,707333364,2428196399,1310986910,232648633,1033200058,1023400198,401165997,75318447,672132126,1475101771,916998839,943454722,95851782,372417731,153763719,133648149,20514204,287411868,66855999]⟩,⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr7,fr38,fr71,fr72,fr277,fr331,fr332,fr112,fr458,fr456,fr434,fr444,fr446],[3,3371651121,544555262,649984234,640184374,401165997,75318447,1574776919,672132126,2449862135,707333364,(-394013917),153763719,133648149,434556114,66855999,20514204,1368224309,947100443,61542612]⟩,⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr8,fr277,fr225,fr332,fr112,fr458,fr456,fr440,fr459,fr446,fr185],[12,7440534282,7077945318,2599936936,2560737496,1604663988,301273788,1272864669,1415663835,6046070202,(-1576055668),4899724270,534592596,1738224456,267423996,82056816,615054876,1069440588,246170448,(-2829333456)]⟩,⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr57,fr38,fr277,fr332,fr458,fr456,fr440,fr459,fr446,fr212,fr213,fr151,fr443],[3,3371651121,544555262,649984234,640184374,401165997,75318447,875085216,672132126,(-394013917),133648149,66855999,20514204,153763719,267360147,1429766921,(-198778326),235777788,2449862135,1368224309]⟩,⟨[fr544,fr2,fr24,fr3,fr13,fr5,fr6,fr7,fr8,fr277,fr332,fr451,fr333,fr490,fr212,fr213,fr151,fr440,fr459,fr278],[1,650997035,256083823,3266620,133721999,25106149,224044042,384100551,1123883707,(-558127555),44549383,22285333,6838068,44570666,(-66259442),78592596,1670199877,51254573,65063587,640184374]⟩,⟨[fr544,fr34,fr15,fr3,fr4,fr13,fr5,fr43,fr38,fr8,fr91,fr332,fr451,fr333,fr490,fr212,fr213,fr440,fr459,fr279],[6,4396239742,1844286098,1693982385,1674382665,802331994,150636894,596892068,1344264252,1750170432,1291988675,267296298,133711998,41028408,267423996,(-397556652),471555576,307527438,390381522,5058007776]⟩]
private theorem frk48:FQ.allOk 19 frc48=true:=by decide +kernel
@[reducible] private noncomputable def frc49:List FQ.C:=[⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr277,fr332,fr458,fr456,fr440,fr459,fr446,fr212,fr213,fr223,fr135,fr443],[3,3371651121,544555262,649984234,640184374,401165997,75318447,672132126,(-394013917),133648149,66855999,20514204,153763719,267360147,1429766921,(-198778326),235777788,2449862135,2219349468,1368224309]⟩,⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr277,fr332,fr451,fr333,fr490,fr212,fr213,fr223,fr135,fr440,fr459,fr282],[3,512117279,3404089104,649984234,640184374,401165997,75318447,672132126,(-394013917),133648149,66855999,20514204,133711998,(-198778326),235777788,2449862135,2219349468,153763719,195190761,2859533842]⟩,⟨[fr544,fr34,fr2,fr3,fr4,fr13,fr5,fr6,fr38,fr8,fr72,fr277,fr225,fr332,fr458,fr456,fr440,fr459,fr446,fr218],[12,7440534282,7077945318,2599936936,2560737496,1604663988,301273788,1272864669,1415663835,6046070202,1091109000,(-1576055668),4899724270,534592596,267423996,82056816,615054876,1069440588,246170448,1738224456]⟩,⟨[fr570,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr91,fr14,fr331,fr112,fr484,fr485,fr321,fr486],[10,14446287360,5064547442,1846226224,3429287148,2867011265,1795404845,1000,262821940,393139410,2700038380,376605260,2363131071,215224798,358891892,6818531096,152975800,289162630,664843492,867487890]⟩,⟨[fr570,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr106,fr72,fr74,fr91,fr331,fr112,fr484,fr485,fr321,fr446],[6,8180407124,2482472810,1720206759,1077242907,600,157693164,235883646,4612556404,2112163896,1568066900,225963156,487365292,896068169,344470014,3042226752,91785480,173497578,528040974,520492734]⟩,⟨[fr570,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr91,fr331,fr449,fr112,fr484,fr485,fr434,fr486],[14,20224802304,6746006742,1895997360,4284462492,4013815771,2513566783,1400,367950716,550395174,3780053732,527247364,3136203661,2117356,801646010,10234662888,214166120,404827682,430449596,2016129056]⟩,⟨[fr570,fr37,fr2,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr63,fr106,fr72,fr91,fr331,fr112,fr487,fr488,fr490,fr321],[26,37560347136,13114256018,9212810388,6591021545,3804844853,2600,683337044,1022162466,5779877244,1726415488,997126072,979173676,6117357119,1492703394,19022960008,397737080,751822838,795474160,3748171908]⟩,⟨[fr614,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr91,fr14,fr331,fr112,fr484,fr485,fr321,fr486],[60,86409394920,30639234708,11832419996,20399441572,16500939780,11449476720,6000,1572052920,2351539620,15587152880,2021949600,13762253544,1297288227,2164786833,39651613164,2644450980,514319940,7453688793,1542959820]⟩,⟨[fr614,fr37,fr2,fr15,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr72,fr91,fr331,fr449,fr112,fr484,fr485,fr321,fr446],[42,60486576444,20409633714,6207032834,12722863228,11550657846,8014633704,4200,1100437044,1646077734,10911007016,1415364720,9114662190,2206236189,217216353,29831790378,1851115686,360023958,5908467561,1297288227]⟩,⟨[fr614,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr312,fr72,fr74,fr91,fr331,fr112,fr487,fr488,fr446,fr443,fr321],[2,2712873166,833937712,550031326,381649224,200,52401764,78384654,443298664,667337984,67398320,167439998,281336730,115402502,962477038,88148366,17143998,443512637,267215905,166834496]⟩,⟨[fr614,fr37,fr2,fr311,fr3,fr4,fr13,fr5,fr6,fr312,fr106,fr72,fr74,fr91,fr331,fr112,fr487,fr488,fr446,fr321],[3,3313228607,2006987710,756081142,825046989,572473836,300,78602646,117576981,244925834,801647715,101097480,1007241139,422005095,173103753,1443715557,132222549,25715997,264445098,250251744]⟩]
private theorem frk49:FQ.allOk 19 frc49=true:=by decide +kernel
@[reducible] private noncomputable def frc50:List FQ.C:=[⟨[fr408,fr37,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr106,fr72,fr91,fr449,fr450,fr112,fr451,fr452,fr428,fr453],[3,4069348314,2230617387,237037676,993037600,374583171,727052295,10414869459,74036022,1098538383,800897540,94921236,1189020489,363204129,141541326,14628048,2365933152,102665439,28994511,361500252,86983533]⟩,⟨[fr408,fr37,fr2,fr24,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr74,fr277,fr449,fr450,fr112,fr451,fr452,fr428,fr454],[3,3905754638,2663099365,500844390,581822644,621809256,974278380,10414869459,74036022,1098538383,864178364,1189020489,163593676,494452170,141541326,14628048,2017999020,102665439,28994511,361500252,86983533]⟩,⟨[fr408,fr37,fr2,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr74,fr277,fr449,fr450,fr112,fr455,fr456,fr454,fr457,fr428],[3,3274568798,2477847895,108433264,464012796,816481920,10414869459,74036022,1098538383,864178364,1189020489,794779516,178859250,141541326,14628048,1544609640,102665439,28994511,731896878,526566000,243152907]⟩,⟨[fr408,fr37,fr2,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr106,fr72,fr91,fr225,fr449,fr450,fr112,fr455,fr456,fr454,fr428],[1,1356449438,675413835,124861057,242350765,3471623153,24678674,366179461,581739180,324203876,236652958,396340163,29809875,114391042,47180442,4876016,514869880,34221813,9664837,68443626,81050969]⟩,⟨[fr544,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr91,fr318,fr449,fr450,fr112,fr451,fr452,fr428,fr453],[30,33716511210,16883687988,5775480946,9759371492,8469911925,8371913325,4011659970,753184470,6721321260,7397831560,7073333640,3748998099,537364017,1537637190,799117473,19353308124,668559990,205142040,3673874643,615426120]⟩,⟨[fr544,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr277,fr449,fr450,fr556,fr112,fr451,fr452,fr428,fr454],[21,23601557847,11388690378,3183054235,6186723224,8338291410,8269692390,2808161979,527229129,4704924882,5178482092,4951333548,4818706125,1076346033,828971310,106565733,14407098114,467991993,143599428,2841301329,537364017]⟩,⟨[fr544,fr34,fr2,fr15,fr416,fr3,fr4,fr13,fr5,fr6,fr410,fr72,fr277,fr449,fr450,fr112,fr455,fr456,fr454,fr457,fr428],[3,3371651121,1475100542,151011581,656034764,1115256874,1105457014,401165997,75318447,672132126,739783156,707333364,536531363,153763719,133648149,1830374034,66855999,20514204,266585321,132873323,348954480]⟩,⟨[fr544,fr34,fr2,fr416,fr3,fr4,fr13,fr5,fr6,fr7,fr410,fr8,fr72,fr277,fr449,fr450,fr112,fr455,fr456,fr557,fr428],[3,2838480479,1475100542,807046345,1115256874,1105457014,401165997,75318447,672132126,80135899,588771575,533170642,707333364,536531363,153763719,133648149,1830374034,66855999,20514204,133711998,348954480]⟩]
private theorem frk50:FQ.allOk 20 frc50=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalG256At512x65_0:Rules53 .g 512 ⟨17491843,17867274,-16783322,3998760,9868150,-13866311,-2823186,0,448575,27732771,252280,1836973,-5336112,0,538224,355293,235265⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 0 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 5 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 7 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut ue erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut ue erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 14 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 uv uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 16 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.pay.floor ut uv av cm hg ie gr hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.pay.floor ut uv av cm hg ie gr hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.pay.pos ut uv hg ie hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 17 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.pay.pos h.pay.pole.1 ur ie hs g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ur cm ie hs lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 8 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 19 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
      ·rcases step53 w (666) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d3x0
     ·rcases step53 k (333) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.pay.pos um hg ie high.eq wax0 wax1 wax2 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.pay.pos uv hg high.eq wax0 wax1 wax2 d1x0 d1x1 d1x2 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 14 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 15 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 16 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 17 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 21 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 22 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.b0 h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 24 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 25 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 26 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 av ie lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1 d2x1
    ·rcases splitGap53 h.q.hp (by decide) (341) with d2x0|d2x0
     ·rcases step53 r (682) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 0 h.q.hv.1 h.q.hv.2 h.q.ha lm high.eq g0x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 27 ζ h.q.hL h.q.hX h.b0 h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y d0x0 d1x2 d1x3 d2x0 d3x0
     ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 28 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 ut ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 29 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 ut ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d2x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 30 ζ h.q.hL h.q.hX h.q.hi h.b0 ut ie high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d2x0 d3x3
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (725) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk17 31 ζ h.q.hL h.q.hX h.q.hi h.q.ha h.b0 ut lm high.eq g0x0 g0x1 y d1x0 d1x1 d1x3 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 2 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av lm high.w2 g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 3 ζ h.q.hL h.q.hX h.q.he.1 h.b0 h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
theorem cLocalG256At512x65_1:Rules53 .g 512 ⟨17490731,17867645,-16783673,4003096,9864103,-13866599,-2820666,0,431926,7203980,252285,1835228,-5310117,0,527383,361712,235055⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 2 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 23 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 27 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 29 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut ue erz z0x0 z0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk13 31 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut ue erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 ut uk cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos ut uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 8 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 5 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 6 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 7 ζ h.q.hc h.q.hi h.q.hr h.q.hs h.b0 h.pay.pos h.pay.pole.1 ur ue hs g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 7 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 12 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·rcases step53 p (1653) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 19 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 20 ζ h.q.hc h.q.hX h.q.ha h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 21 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (341) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 24 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 26 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 ut lm high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 30 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk18 31 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (725) with d4x0|d4x0
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 0 h.q.ha high.eq g0x0 d1x1 d2x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 1 ζ h.q.hL h.q.hX h.b0 ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d1x3 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 ut high.eq g0x0 g0x1 y d1x0 d1x2 d1x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (725) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d3x0
      ·rcases step53 p (832) with d4x0|d4x0
       ·rcases step53 w (1365) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 high.eq g0x0 d0x0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 h.q.hv.2 un high.eq high.w5 g0x0 d0x0 d1x0 d1x1 d3x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 lm high.eq g0x0 d1x1 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 4 ζ h.q.hL h.q.hX h.b0 ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d2x0 d5x0 d6x1 d6x2 d6x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d3x0 d6x1 d6x3
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d1x1 d5x0
        ·rcases step53 w (1365) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut high.eq g0x0 g0x1 y d1x0 d1x3 d2x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d3x0 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 10 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalG256At512x65_2:Rules53 .g 512 ⟨17496592,17865690,-16781823,4002486,9863192,-13865078,-2811703,0,424846,50,252257,1844428,-5306785,0,527271,362991,234309⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 4 ζ h.q.hc h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un ue ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 10 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 k (144) with d2x0|d2x0
     ·rcases step53 p (2009) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 16 ζ h.q.hc h.q.hL h.q.hX h.b0 h.limit re ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.1 h.q.hv.2 z0x0 d1x3 d2x0 d3x0 d4x0 d4x1 vr
      ·rcases step53 k (143) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ez ezr z0x0 z0x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.pay.pos h.pay.pole.1 h.pay.floor uv av cm hg z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 23 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 18 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 9 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 19 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 10 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 20 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 un uv hg hs wax0 wax1 wax2 wax3 d0x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 24 ζ h.q.hc h.q.hi h.b0 h.pay.pos re ut uk ue hk g0x0 wax0 wax1 wax2 d0x0 d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 25 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 26 ζ h.q.hc h.q.he.2 h.b0 h.so h.pay.pos h.pay.pole.1 re hs g0x0 wax0 wax1 wax2 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 27 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.pay.pos uk ur hk g0x0 wax0 wax1 wax2 d0x0 d2x0 d2x1
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 28 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax1 wax2 d0x0 d0x5 d1x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.pay.pos h.pay.pole.1 av cm hs hX lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 21 ζ h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uv ue cm hs rv lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 24 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 25 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d2x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 27 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (341) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 29 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 30 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk19 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut uv high.eq high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 5 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y d0x0 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (340) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 4 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 k (725) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 7 ζ h.q.hL h.q.hX h.q.hv.1 h.b0 ut high.eq high.w2 g0x0 g0x1 y d0x0 d1x0 d1x3 d2x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 8 ζ h.q.hL h.q.hX h.q.he.2 h.b0 ut high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x2 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 ut high.eq g0x0 g0x1 y d1x0 d1x2 d1x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pole.1 high.eq high.w2 g0x0 g0x1 y d0x0 d1x3 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (725) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 4 h.q.he.2 lm high.eq g0x0 d0x0 d1x1 d2x0 d3x0
      ·rcases step53 p (832) with d4x0|d4x0
       ·rcases step53 w (1365) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 2 h.q.he.2 high.eq g0x0 d0x0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·rcases h.highCash64 high with ⟨d6x0,d6x1⟩|d6x0|⟨d6x0,d6x1,d6x2,d6x3⟩|⟨d6x0,d6x1,d6x2,d6x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 0 h.q.hv.1 h.q.hv.2 un high.eq high.w5 g0x0 d0x0 d1x0 d1x1 d3x0 d4x0 d6x1
         ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 1 h.q.he.2 lm high.eq g0x0 d1x1 d2x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 11 ζ h.q.hL h.q.hX h.q.he.2 h.b0 ut high.eq g0x0 g0x1 y d0x0 d1x0 d2x0 d3x0 d6x1 d6x2 d6x3
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d3x0 d6x1 d6x3
       ·rcases step53 r (682) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 2 h.q.he.2 h.q.ha lm high.eq high.w2 g0x0 d1x1 d5x0
        ·rcases step53 w (1365) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut high.eq g0x0 g0x1 y d1x0 d1x3 d2x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 ut lm high.eq g0x0 g0x1 y d1x0 d2x0 d3x0 d4x0 d6x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 15 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 ut ie lm high.eq g0x0 g0x1 y d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 16 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 12 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.pay.pos ut av yn ya la high.eq g0x0 g0x1 y d0x0 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 17 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.pay.pole.1 h.pay.floor ut av lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 18 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
theorem cLocalG256At512x65_3:MixRules62 .skip 512 ⟨1790044105,1773050284,-1665436117,345977566,1030038372,-1376015833,-430725405,0,15000000020,2752031716,25034378,167221836,-388491912,15000000000,1170533,52536119,25133492⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 30 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x1 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 19 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.floor un ez ezr erz hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut ezr erz hz.hw z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.hr h.bi h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit h.oddLimit ut ay erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 24 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 25 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 29 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor um rb ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk14 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk20 31 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 16 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 17 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 19 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 20 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 21 ζ h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur cm ie hs lmu xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 22 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 d1x1 d1x2
   ·rcases step53 r (409) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 25 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie high.eq wax0 wax1 wax2 wax3 d0x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases step53 a (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 26 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un av high.eq g0x0 wax0 wax1 wax2 wax3 d0x0 d2x0
      ·rcases step53 k (307) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 4 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 wax3 d0x0 d1x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 27 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 wax3 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 28 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 wax3 d1x1 d1x2
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 29 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3
      ·rcases step53 w (666) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·rcases step53 k (333) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 6 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 7 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d3x0 d4x0
     ·rcases step53 k (333) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 30 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 wax2 d1x1 d1x2 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk29 31 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos uv hg high.eq wax0 wax1 wax2 d1x0 d1x1 d1x2 d2x0
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x3 d1x0
      ·rcases step53 p (4239) with d2x0|d2x0
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 2 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 3 h.q.hv.2 ie high.eq g0x0 wax0 d0x3 d1x0 d2x0 d3x0 d3x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x0
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 8 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 12 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm high.eq high.w2 g0x1 y
theorem cLocalG256At512x65_5:MixRules62 .aux 512 ⟨1865435965,1747946257,-1641628520,484701530,871754878,-1356449388,-7576514,0,396340163,2712898826,24678674,366179461,-803652539,3471623153,47180442,4876016,9664837⟩ 34221813:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 8 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 9 ζ h.q.hc h.q.hi h.bi h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 21 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x2 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 22 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x2 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases step53 w (-16) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 23 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr z0x0 z0x1 d0x3 d1x1 d2x0 d3x0
      ·rcases step53 p (2009) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 24 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d1x1 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 25 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x0 z0x1 d0x0 d0x3 d1x1 d2x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 6 h.q.he.1 h.q.hv.2 z0x0 d0x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (143) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 un ezr z0x0 z0x1 d1x1 d3x0 d4x0 d5x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 28 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1 d1x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 30 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk30 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 ut rb ez ezr z0x0 z0x1 d0x1 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 9 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pole.1 re ut ue erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases h.zeros60 with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d3x0 d4x0 d5x0
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d6x0|d6x0
         ·rcases step53 r (128) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 12 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ay ez z0x1 d0x0 d0x1 d0x2 d3x0 d4x0 d5x1 d6x0 d7x0
         ·rcases step53 w (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d3x0 d4x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d4x0 d7x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d5x1 d5x2
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d5x1 d5x2 d5x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d3x0 d4x0 d5x1 d5x2 d5x3
       ·rcases h.fix with d5x0|⟨d5x0,d5x1,d5x2⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d4x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 16 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d3x0 d4x0 d4x2 d5x2
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d3x3 d3x5 ve
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 16 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos um ut kwz z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 17 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x1 d3x0 d3x5 ve
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 5 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.pole.1 h.pay.floor un av uk cm hg ie lf z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 17 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 6 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 18 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 19 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 20 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 21 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (281) with d3x0|d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 8 ζ h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x0 d2x2 d3x0
     ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
      ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
       ·rcases step53 k (230) with d6x0|d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 22 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie z0x0 z0x1 d1x0 d2x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 23 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie z0x0 z0x1 d1x0 d2x2 d3x0 d4x0 d5x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um uv hg z0x0 z0x1 d0x0 d1x0 d2x2 d5x1 d5x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 10 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x2 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 11 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x2 d4x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x2 d4x0 d4x1
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 13 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 14 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 15 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 24 ζ h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 16 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 17 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 18 ζ h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.floor ut uv av cm hg ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 19 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 20 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 21 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 22 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk40 22 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv hg ie hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hs g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases step53 w (170) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases h.fix with d6x0|⟨d6x0,d6x1,d6x2⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 0 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 5 ζ h.q.hc h.q.he.1 h.bi h.cz h.pay.pos um av ie hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0 d5x0 d6x2
        ·have vr:=hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 1 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie hk wax0 wax1 wax2 wax3 d2x0 d3x3 d5x0 d5x5
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 25 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos um ut ie hs g0x0 wax1 wax2 wax3 d3x3 d4x0
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.so h.cz h.pay.pos h.pay.pole.1 un av uk ie hs lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.so h.cz h.pay.pos h.pay.pole.1 un av uk ie hs lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.so h.cz h.pay.pos h.pay.pole.1 un av uk ie hs lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 26 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.so h.cz h.pay.pos h.pay.pole.1 ut uk ie hk g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 1 ζ h.q.he.1 h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 2 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm ie hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 3 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm hs rv lmu xmu g0x0 y2 y d0x0 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 8 ζ h.q.he.1 h.q.hi h.q.hr h.so h.cz h.pay.pos h.pay.pole.1 ut uk ie hk xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 9 ζ h.q.he.1 h.q.hi h.q.hr h.so h.cz h.pay.pos h.pay.pole.1 ut uk ie hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 10 ζ h.q.he.1 h.q.hi h.q.hK h.bi h.so h.cz h.pay.pos ut uk cm ie rv xmu y2 y d0x0 d1x0 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 2 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 5 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3
      ·rcases step53 w (666) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d0x2 d2x0 d4x0
     ·rcases step53 k (333) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 6 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg ie high.eq wax0 wax1 wax2 d0x2 d2x1 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos uv hg high.eq wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x2 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 8 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut ie lm high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0
     ·rcases step53 p (1679) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 10 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 11 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 12 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 13 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.cz h.pay.floor av ie lm high.eq g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 19 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.ha h.bi h.cz ut ie high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 20 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 22 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 23 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk41 24 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ie lm high.eq g0x0 g0x1 y y2
theorem cLocalG256At512x65_8:MixRules62 .psi 512 ⟨1768152009,1780391464,-1672322880,374013507,1007701024,-1381707511,-277161092,0,30648866,272700282,25137912,213482628,-535472328,10000,51649531,0,9651048⟩ 40337128:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 0 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 1 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 20 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 22 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 23 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 24 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 25 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk21 31 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases step53 k (144) with d3x0|d3x0
      ·rcases step53 p (2009) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (-16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 0 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x1 d0x3 d1x0 d1x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 1 ζ h.q.hc h.q.hL h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d1x1 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.1 h.q.hv.2 z0x0 d0x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (143) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x1 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 7 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 8 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 9 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.ha h.b0 h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.b0 h.cz h.pay.floor av ezr erz z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 16 ζ h.q.hc h.q.hL h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 17 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 18 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 19 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.pay.pole.1 ut ezr erz z0x0 z0x1 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 21 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ez kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.pay.pos ut uk ez kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 23 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 24 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 29 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 30 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 25 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 26 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 27 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 28 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk31 31 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 29 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm gr her z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 3 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 4 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 5 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor un uv av cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 6 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 7 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 5 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hs rv lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 30 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un uk ue hk g0x0 wax0 wax2 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk22 31 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut uk hs g0x0 wax0 wax2 d2x2 d4x0
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases splitGap53 h.q.hp (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 0 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hs g0x0 wax0 wax2 d2x2 d3x0 d3x5 d5x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 11 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 12 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue cm hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 13 ζ h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 14 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hs rv lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hs rv g0x0 y2 y d1x0 d1x1 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 14 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x0 d3x1 d3x2
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax2 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk32 17 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 0 ζ h.q.hc h.q.hv.1 h.q.hv.2 h.b0 h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x2 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 1 ζ h.q.hc h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 2 ζ h.q.hc h.q.he.2 h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (341) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 4 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 5 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 12 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 13 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 14 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 15 ζ h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 16 ζ h.q.hL h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 17 ζ h.q.hL h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 18 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz ut uv high.eq high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 19 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 19 ζ h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 20 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq g0x0 g0x1 y y2 d0x0
   ·rcases splitGap53 h.q.hp (by decide) (511) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 6 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha lm g0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 21 ζ h.q.hi h.b0 h.so h.cz h.pay.pos high.eq g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases step53 r (1024) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 3 ζ h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 high.w2 g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 22 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x0 d6x0
        ·rcases step53 k (1024) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 4 h.q.hv.1 h.b0 h.so high.eq g0x0 d0x0 d1x0 d4x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 4 ζ h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 g0x0 g0x1 y y2 d0x0 d0x1 d1x0 d2x0 d3x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq d4x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 3 h.q.hv.1 ie lm high.eq d4x0 d5x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 23 ζ h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 24 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x0 d4x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 25 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d3x1 d3x2
     ·rcases splitGap53 h.q.hp (by decide) (512) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 4 h.q.he.2 h.q.hv.2 high.eq high.w2 g0x0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 26 ζ h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 g0x1 y y2 d0x0 d0x1 d2x0 d2x1 d2x5 d3x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 27 ζ h.q.hL h.q.he.2 h.b0 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 28 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At512x65_9:MixRules62 .skip 512 ⟨1791594112,1772573279,-1664926590,345922992,1029705196,-1375621168,-431475292,0,131029922,1628822535,25027251,168021180,-386212303,10000,0,52610867,25376411⟩ 0:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT yW h lev hb0 hz cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 7 ζ h.q.hc h.q.hi h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ezr erz z0x0 z0x2 z0x3
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 6 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re ez ezr erz az hz.hw z0x0 z0x1 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 7 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz un ez ezr erz az hz.hw z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 11 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hr h.bi h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3
    ·rcases step53 p (2459) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 12 ζ h.q.hc h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d1x0 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut erz z0x0 z0x1 d1x0 d1x3 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 14 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 ut ue ez z0x0 z0x1 d1x3 d3x0 d4x0
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 15 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 z0x0 z0x1 d1x3 d2x0 d3x0 d3x1 d3x5 ve vr
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 16 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 5 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz h.limit h.pay.pole.1 h.oddLimit un ay ez ezr erz z0x0 z0x1 d1x3
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 17 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az hz.hw z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 18 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor um rb ez ezr erz az z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk12 8 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 un uk ez kz kwz z0x0 z0x1
 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 19 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 6 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 20 ζ h.q.hX h.q.hi h.b0 h.so h.cz h.pay.pos ut uv cm hg ie gr her z0x0 z0x1
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 21 ζ h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut uv cm hg ie ef gr her z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 7 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 8 ζ h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 29 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 9 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 30 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 10 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk33 31 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 11 ζ h.q.hc h.q.hi h.q.hv.2 h.bi h.cz h.pay.pos ut uv hg ie hk hs wax0 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 uk ur hs rv g0x0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av cm hk hs hX xmu g0x0 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 12 ζ h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uk cm hk hs rv xmu g0x0 y d0x0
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 13 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax2
   ·rcases splitGap53 h.q.hp (by decide) (230) with d0x0|d0x0
    ·rcases step53 r (460) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 14 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 15 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 d0x0
   ·rcases step53 r (409) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 16 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 un av hg ie la high.eq wax0 wax2 wax3 d0x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 17 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 high.eq g0x0 wax0 wax2 wax3 d0x0 d1x0 d2x0 d3x0
       ·rcases step53 k (307) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 23 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 wax3 d0x0 d2x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 18 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 hg high.eq wax0 wax2 wax3 d1x0 d2x0 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 19 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 wax3 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 20 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax2 wax3 d1x0 d1x1 d1x5
   ·rcases step53 r (358) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 21 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 hg la high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 24 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 22 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d2x1 d2x2
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 23 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hg ie high.eq wax0 wax1 wax2 d1x0 d1x1 d1x5
   ·clear * - wax0 extra
    rcases extra with _|_|_|_|_|_|⟨_,_,_,bad⟩|_ <;> first | contradiction | omega
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
       ·rcases splitGap53 h.modT (by decide) (95) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 24 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz av ie lm high.w2 g0x0 wax0 y7 d0x1 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 25 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 y7 d2x0 d3x0
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases step53 k (554) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 26 ζ h.q.hc h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 y7 d0x1 d2x0 d3x0 d4x0
         ·rcases splitGap53 h.modT (by decide) (95) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 27 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz high.eq g0x0 eq7 y7 d0x1 d1x0 d2x0 d3x0 d4x0 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 28 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor high.eq g0x0 eq7 y7 d1x0 d2x0 d3x0 d4x0 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (171) with d4x0|d4x0
         ·rcases step53 r (342) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 7 h.q.hv.1 hg ie lm d2x0 d3x2 d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 29 ζ h.q.hc h.q.hX h.q.hv.2 h.bi h.cz h.pay.floor um lm high.eq g0x0 wax0 y7 d0x1 d1x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 30 ζ h.q.hc h.q.hX h.q.he.1 h.bi h.cz h.pay.floor um ie high.eq high.w5 g0x0 wax0 y7 d0x1 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x4
     ·rcases splitGap53 h.q.hp (by decide) (170) with d1x0|d1x0
      ·rcases step53 p (4213) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 5 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk23 31 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz ut hg lm high.w2 wax0 y7 d0x0 d1x0 d2x0
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 p (4239) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 0 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 1 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 2 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 y7 d0x3 d1x0 d2x0 d2x1 d2x5
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 8 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk7 5 h.q.hi high.eq g0x0 d0x1 d0x2 d1x0 d2x0 d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 3 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d3x1 d3x2 d3x3
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 4 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x1 d1x0 d2x0 d3x3
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 5 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 6 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 7 ζ h.q.hc h.q.hX h.q.hi h.q.hv.1 h.bi h.cz ut lm high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 8 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz ut uv ie high.eq high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 10 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 11 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 12 ζ h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 13 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq g0x0 g0x1 y d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 14 ζ h.q.he.1 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y d0x0 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 15 ζ h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 16 ζ h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av cm lm la high.eq high.w2 g0x1 y
theorem cLocalG256At512x65_10:MixRules62 .aux 512 ⟨1774880742,1778147362,-1670199877,558127555,821839975,-1379960510,-82056819,0,235777788,256076803,25106149,224044042,-734481054,133721999,51254573,44549383,6838068⟩ 22285333:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 17 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 18 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1 d1x2
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1 d2x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1 d2x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases step53 k (144) with d3x0|d3x0
      ·rcases step53 p (2009) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (-16) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr z0x1 d0x3 d1x0 d1x1 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 14 ζ h.q.hc h.q.hL h.q.hX h.b0 h.cz h.limit ut ez z0x0 z0x1 d0x0 d0x3 d1x1 d3x0 d4x0 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 5 h.q.he.1 h.q.hv.2 z0x0 d0x3 d3x0 d4x0 d5x0 d5x1 vr
       ·rcases step53 k (143) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x1 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d1x1 d4x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 un ez ezr z0x0 z0x1 d0x3 d1x1 d2x0 d3x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1 d1x2
   ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1 d1x2
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 20 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 21 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 22 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 23 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 24 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 25 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 28 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ez ezr erz az hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 29 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.limit ut ue rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 30 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.b0 h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk34 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d0x0 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (63) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 5 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (128) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 21 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ay z0x1 d0x0 d0x1 d0x2 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 22 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 z0x1 d0x0 d0x1 d0x2 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez z0x0 z0x1 d0x1 d0x2 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 h.pay.floor z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos uk z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d3x0 d3x2 d4x2
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 24 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 z0x0 z0x1 d0x1 d0x2 d2x0 d2x3 d2x5 ve d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 25 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d2x0 d2x5 ve d3x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 26 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 27 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.q.hK h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 9 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 10 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos un ut av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 11 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un uv z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 11 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 12 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 13 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 14 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 15 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg z0x0 z0x2 d0x1 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.bucket hg with d4x0|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩
       ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·rcases step53 k (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 16 ζ h.q.hc h.q.hX h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ef her z0x0 z0x2 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 17 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 her z0x2 d0x0 d0x1 d1x2 d3x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 15 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos um hg ef z0x0 z0x2 d0x1 d1x2 d2x0 d3x0 d5x1 d5x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk42 16 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 0 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 1 ζ h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av z0x2 d0x0 d0x1 d1x2 d2x0 d4x0 d4x1
      ·rcases step53 r (513) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 1 hg d0x0 d2x0 d3x1 d3x3 d4x0
       ·rcases h.bucket hg with d5x0|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩|⟨d5x0,d5x1⟩
        ·rcases splitGap53 h.q.hp (by decide) (256) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 4 h.q.he.2 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 18 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x0 z0x2 d0x1 d1x2 d3x0 d3x5 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 2 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 3 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 4 ζ h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 z0x2 d0x0 d0x1 d1x2 d2x0 d3x0 d3x1 d3x5 d5x0 d5x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.floor ut uv av cm gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 6 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 7 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.cz h.pay.pole.1 h.pay.floor uv av cm gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk47 15 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hk hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 8 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 9 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 10 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 11 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hg hk wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 1 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hk wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hk g0x0 wax1 wax2 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 3 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos ut av hg hk wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 12 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv hk g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu2 xmu2 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu2 xmu2 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue hg hk lmu xmu wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 13 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 19 ζ h.q.hc h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un ue hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 20 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut ue hs g0x0 wax0 wax1 wax2 d2x2 d6x0
      ·have vr:=hv d3x0
       rcases nearDiv53 nuq2 with d4x0|⟨d4x0,d4x1⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d2x2 d3x0 d3x5 d4x0
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 14 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d1x0 d2x2 d3x0 d3x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 21 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d2x2 d3x0 d3x5 d6x0
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 4 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hX lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 5 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu2 xmu2 xmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 5 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos un ut uv cm hk lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk50 7 ζ h.q.he.2 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ue cm hk lmu xmu g0x0 y2 y d1x1 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 6 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue hk rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 8 ζ h.q.hi h.q.hr h.b0 h.cz h.pay.pos h.pay.pole.1 un ue hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d5x0 d5x1 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk48 9 ζ h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos re ut ue hs xmu y2 y d1x1 d3x0 d3x1 d5x0 d5x1 d6x0
       ·have vr:=hv d4x0
        rcases nearDiv53 nuq with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 0 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1 d4x0 d4x5 d5x0
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 h.q.he.2 vr d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 1 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y2 y d1x1 d3x0 d3x1 d4x0 d4x5 d5x0 d5x1 d6x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 2 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm hk rv xmu2 y2 y d1x0 d1x1 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    rcases step53 r (511) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 7 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 22 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 hw g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 8 h.q.hv.1 h.q.hv.2 h.b0 h.so hg hw high.eq wax0 d2x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk43 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 23 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d0x2 d2x0 d3x1 d3x2
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 2 h.q.he.2 hg high.eq wax0 d2x1 d2x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d0x2 d2x0 d2x1 d2x5 d3x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 3 ζ h.q.hc h.q.hX h.q.he.2 h.b0 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x1 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases step53 p (1653) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 4 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 5 ζ h.q.hc h.q.hX h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x2 d0x3 d1x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 6 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x2 d2x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 7 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pole.1 high.eq high.w2 g0x0 wax0 wax1 wax2 d0x3 d1x2 d3x0 d3x1 d3x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases step53 r (341) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 3 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d3x0
      ·rcases splitGap53 h.q.hp (by decide) (170) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 5 h.q.he.2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 8 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.b0 h.cz ut lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x0 d2x2 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 9 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.b0 h.cz h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 y7 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 16 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.b0 h.cz h.pay.floor uv av lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.ha h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x2 d0x3 d1x1
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 18 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax1 ge8 d0x0 d0x3 d1x0 d2x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 20 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 21 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 22 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At512x65_11:MixRules62 .psi 512 ⟨1754015519,1861176161,-1748795582,359080969,1085558767,-1444623736,-275547253,0,37660526,2889252472,26282194,39313941,-581672522,100,57411669,0,28916263⟩ 15297580:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 25 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 26 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk24 31 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 3 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 5 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 7 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 8 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 14 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 15 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 16 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 19 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 18 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 23 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 20 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 21 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 25 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor ur ezr erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 26 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 27 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 29 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 30 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk25 31 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 6 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 8 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 27 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 28 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 29 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·rcases h.fix with d2x0|⟨d2x0,d2x1,d2x2⟩
     ·rcases splitGap53 h.q.hp (by decide) (511) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 24 ζ h.q.hL h.q.he.2 h.q.ha h.q.hK h.b0 h.cz h.pay.floor ut cm hg ie lf z0x1 d0x0 d1x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 25 ζ h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.floor ut uv av cm ie lf z0x1 d0x0 d1x1 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 26 ζ h.q.hL h.q.he.1 h.q.ha h.q.hK h.b0 h.cz h.pay.pos h.pay.floor uk cm hg ie z0x1 d0x0 d1x1 d2x1 d2x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 9 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 27 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 28 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 10 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 11 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 12 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 13 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 29 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 30 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk35 31 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 14 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie gr z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 1 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm hg ie gr hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 2 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 3 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 23 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 5 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk44 24 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hs lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 15 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 3 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm ie hs lmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 5 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 4 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 6 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk ur cm hs lmu g0x0 y2 y d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 5 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut ue cm ie hs g0x0 y2 y d0x0 d1x0 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 9 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
    ·rcases step53 r (460) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 10 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·rcases step53 r (462) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 6 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax1 d0x1 d2x0 d2x1 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 11 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3
      ·rcases step53 w (666) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d4x0
     ·rcases step53 k (333) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 7 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x1 d2x2 d3x0 d4x0
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d5x0
        ·rcases step53 r (360) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 hg high.eq wax0 d2x2 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos um high.eq g0x0 wax0 wax2 d0x2 d3x0 d4x1 d5x1 d6x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 14 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
        ·rcases step53 p (658) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d7x0 d8x0
           ·rcases step53 k (426) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 15 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d9x0
         ·rcases step53 k (426) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 16 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk36 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 k (426) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 0 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d6x0
         ·rcases step53 T (686) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 un d7x0 d8x0
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 d4x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 2 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d6x0 d8x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 3 ζ h.q.hc h.b0 h.cz h.pay.floor uv ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 5 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0
     ·rcases step53 p (1679) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 6 ζ h.q.hc h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 8 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 11 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 12 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 16 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 18 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 19 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 20 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 21 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 22 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 23 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 23 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 24 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 25 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 26 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 27 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2
theorem cLocalG256At512x65_12:MixRules62 .psi 512 ⟨1771240425,1855431476,-1743360899,381649224,1058518359,-1440151583,-279160715,0,33699160,2880308165,26200882,39192327,-572392089,100,57701251,0,8571999⟩ 44074183:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 30 ζ h.q.hc h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk15 31 ζ h.q.hc h.q.hi h.b0 h.pay.pos h.pay.pole.1 un ue ezr erz kwz z0x0 z0x1 z0x3 d0x3 d0x4
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 0 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 21 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ue ezr erz az z0x0 z0x1 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 22 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.pay.floor ur ue ezr erz az z0x0 z0x1 d1x1 d2x1 d2x2
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 23 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 24 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1 d3x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 26 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 28 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero66 with d3x0|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d3x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 30 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk26 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d1x3 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d4x0
      ·rcases h.zero67 with d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz ut ezr erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 3 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz hz.hw z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 4 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 5 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pole.1 un ezr erz z0x0 z0x1 d2x1 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 6 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz z0x0 z0x1 d1x0 d2x1 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 8 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 12 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz hz.hw z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 15 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1 d2x2
    ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 11 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 16 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz ut erz hz.hw z0x0 z0x1 d1x0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 13 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut ue erz z0x0 z0x1 d1x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz h.limit ut erz z0x0 z0x1 d1x0 d2x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 17 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1 d2x2
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 9 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 18 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz h.pay.floor ur ue ezr erz az z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 19 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.b0 h.cz ur ezr erz az hz.hw z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 20 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 21 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 22 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 23 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.cz re ut ue erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 24 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 25 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 10 h.q.he.1 h.q.hv.1 h.q.hv.2 h.b0 h.so az hz.hw z0x0 d0x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 26 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz h.pay.floor av ur erz z0x0 z0x1 d1x1 d2x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 27 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.b0 h.cz av ur erz z0x0 z0x1 d0x0 d2x1 d3x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 28 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x1 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 29 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.limit ut ezr erz z0x0 z0x1 d1x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 30 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk27 31 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.b0 h.cz re ut erz z0x0 z0x1 d1x0 d1x2 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x0 d1x3 d2x1
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d1x3 d2x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk16 0 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk16 1 ζ h.q.hc h.q.hL h.q.hi h.b0 h.pay.pos ut uv uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk16 2 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz h.pay.pos ut uv uk ez kz kwz z0x1 d0x0 d0x1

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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 28 ζ h.q.hL h.q.hi h.q.hK h.b0 h.cz h.pay.pos h.pay.pole.1 h.pay.floor uv av uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 2 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x1 d0x0 d1x0 d1x2
   ·rcases compatibleFar67x0 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 29 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 30 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d1x2
  ·rcases hf with d0x0|d0x0
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 3 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 4 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 5 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 6 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
   ·rcases h.far1 hg more z0x0 with d1x0|d1x0
    ·obtain ⟨d2x0,d2x1,d2x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk37 31 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d0x0 d2x2
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 2 d1x0 d2x0
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 0 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
     ·obtain ⟨d3x0,d3x1,d3x2⟩:=compatibleFar67x1 (costs53 mix hp) z0x0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d2x0 d2x1 d3x2
  ·rcases id hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d0x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 7 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm hg ie gr z0x0 z0x2 d0x1 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 d0x0 d1x0
   ·rcases compatibleFar67x2 (costs53 mix hp) z0x0 (by decide) with ⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 3 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x3 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 4 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·obtain ⟨d0x0,d0x1⟩:=compatibleFar67x4 (costs53 mix hp) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 5 ζ h.q.hL h.q.hi h.b0 h.cz h.pay.floor um ut uv av cm ie gr her hw z0x0 z0x1 d0x1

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
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 6 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs hL wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 7 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs hL wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 7 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 8 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax0 wax1 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut hg ie hs wax1 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d2x3
     ·rcases nearDiv53 nuq2 with d2x0|⟨d2x0,d2x1⟩
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 9 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax1 wax3 d0x0 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d2x1 d3x0
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk45 10 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hs wax0 wax1 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 10 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut ie hs g0x0 wax1 wax3 d0x0 d1x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 3 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk46 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk46 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk46 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ue ie hs lmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 8 ζ h.q.hc h.q.he.1 h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hs g0x0 wax0 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,psiSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 7 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs hL lmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 8 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hs lmu2 lmu g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hs lmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk46 1 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um ut cm ie hs lmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk49 10 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm ie hs lmu g0x0 y2 y d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk46 2 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ur cm ie hs g0x0 y2 y d0x0 d1x0 d2x0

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 11 ζ h.q.hc h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (230) with d1x0|d1x0
    ·rcases step53 r (460) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk8 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 12 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x1 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 9 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x1 d1x0 d2x0
     ·rcases step53 r (462) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 6 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x0 d2x2 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos uv g0x0 wax0 wax1 d0x1 d2x0 d2x1 d3x0
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 13 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases step53 r (358) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (178) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d1x0 d2x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (179) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 11 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x2 d1x0 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 0 h.q.he.2 hg high.eq wax0 d3x0 d4x1 d4x3
      ·rcases step53 w (666) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk28 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax2 d0x2 d2x0 d4x0
     ·rcases step53 k (333) with d3x0|d3x0
      ·rcases step53 e (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk9 7 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d2x2 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 14 ζ h.q.hc h.q.hL h.q.hv.1 h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d0x2 d2x1 d2x2 d3x0 d4x0
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d4x0
       ·rcases h.cash67 with d5x0|⟨d5x0,d5x1⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d2x1 d5x0
        ·rcases step53 r (360) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f5 frk5 2 hg high.eq wax0 d2x2 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos um high.eq g0x0 wax0 wax2 d0x2 d3x0 d4x1 d5x1 d6x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
      rcases splitGap53 h.q.hp (by decide) (170) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 16 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz h.pay.floor av ie lm high.w2 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0
      ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
       ·rcases splitGap53 h.modT (by decide) (170) with d5x0|d5x0
        ·rcases step53 p (658) with d6x0|d6x0
         ·rcases step53 a (1) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f10 frk10 0 h.q.he.1 h.q.hi un high.eq g0x0 wax0 d1x1 d3x0 d5x0 d6x0 d7x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 6 ay d7x0 d8x0
           ·rcases step53 k (426) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f11 frk11 1 h.q.hv.1 un ie lm high.eq high.w5 g0x0 wax0 d1x1 d5x0 d6x0 d9x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk38 17 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0 d6x0 d9x0
         ·rcases step53 k (426) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 0 ζ h.q.hc h.q.hv.1 h.b0 h.cz ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 1 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d5x0 d7x0
        ·rcases step53 k (426) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 2 ζ h.q.hc h.q.hv.1 h.b0 h.cz h.pay.floor ie high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d6x0
         ·rcases step53 T (686) with d7x0|d7x0
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 3 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ie high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d3x0 d4x0 d6x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 7 un d7x0 d8x0
          ·rcases splitGap53 h.modT (by decide) (171) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 8 d4x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 4 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d2x2 d3x0 d4x0 d6x0 d8x0
       ·rcases splitGap53 h.q.hp (by decide) (171) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 5 ζ h.q.hc h.b0 h.cz h.pay.floor uv ie lm high.eq g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d4x2 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 6 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor uv high.eq high.w5 g0x0 wax0 wax1 wax2 d1x1 d2x2 d4x0 d5x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases splitGap53 h.q.hp (by decide) (170) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 7 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.cz ut ie high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x3 d1x2 d2x0
     ·rcases step53 p (1679) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 8 ζ h.q.hc h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 9 ζ h.q.hc h.q.he.1 h.q.hi h.b0 h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x2 d2x0 d3x0
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 10 ζ h.q.hc h.q.hi h.q.ha h.b0 h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk6 1 h.q.he.2 h.q.hi high.w2 d0x2 d2x0 d2x1
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
    ·obtain ⟨d1x0,d1x1,d1x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 11 ζ h.q.hc h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x2
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 12 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 14 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d0x0 d1x0
      ·obtain ⟨d2x0,d2x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
       exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 16 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d1x1 d2x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 17 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 18 ζ h.q.hc h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 19 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 20 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 21 ζ h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0 d0x1
   ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 22 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 23 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz ut high.eq high.w2 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 24 ζ h.q.hL h.q.hi h.b0 h.cz ut ie lm high.w2 high.w5 g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 25 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 25 ζ h.q.hL h.q.he.1 h.q.hv.1 h.b0 h.cz ut ie lm high.eq g0x0 g0x1 y y2 d0x0 d1x0 d1x1 d1x3
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 26 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av la high.eq g0x0 g0x1 y y2 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 27 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.w2 g0x0 g0x1 y y2 d0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 28 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 g0x1 y y2 d0x0
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,psiSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk39 29 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
