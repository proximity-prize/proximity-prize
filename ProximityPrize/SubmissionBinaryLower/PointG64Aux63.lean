import ProximityPrize.SubmissionBinaryLower.CompatibleRows67
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore

set_option linter.all false

set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 15))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr9:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr16:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr17:FQ.R:=.le (.k 64) (.v 11)
private noncomputable def fr18:FQ.R:=.le (.mul (-6) (.k 64)) (.v 14)
private noncomputable def fr19:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 16))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr20:FQ.R:=.le (.neg (.k 64)) (.v 12)
private noncomputable def fr21:FQ.R:=.le (.mul (-2) (.k 64)) (.v 16)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr23:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr24:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr26:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr27:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr28:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 64)
private noncomputable def fr29:FQ.R:=.le (.mul (-4) (.k 64)) (.v 13)
private noncomputable def fr30:FQ.R:=.le (.mul (-4) (.k 64)) (.v 14)
private noncomputable def fr31:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr32:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr33:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr34:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr35:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr36:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr38:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr39:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr40:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr41:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr43:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr46:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr49:FQ.R:=.le (.v 9) (.k 219)
private noncomputable def fr50:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr51:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr52:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr53:FQ.R:=.le (.add (.v 0) (.v 1)) (.k 1)
private noncomputable def fr54:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.k 64)
private noncomputable def fr55:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 7))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 7)) (.mul 12 (.v 5))) (.mul 4 (.v 3))) (.k 3)))) (.mul 2 (.v 6))
private noncomputable def fr56:FQ.R:=.le (.v 6) (.k 219)
private noncomputable def fr57:FQ.R:=.eq (.v 1) (.k 1)
private noncomputable def fr58:FQ.R:=.eq (.v 7) (.k 1)
private noncomputable def fr59:FQ.R:=.le (.k 2) (.v 3)
private noncomputable def fr60:FQ.R:=.le (.add (.k 219) (.k 1)) (.v 9)
private noncomputable def fr61:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr62:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr63:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr64:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr65:FQ.R:=.le (.mul (-2) (.k 64)) (.v 15)
private noncomputable def fr66:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 64))
private noncomputable def fr67:FQ.R:=.le (.mul (-8) (.k 64)) (.v 13)
private noncomputable def fr68:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr69:FQ.R:=.le (.mul (-12) (.k 64)) (.v 13)
private noncomputable def fr70:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr71:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr73:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr74:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr75:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr76:FQ.R:=.le (.add (.add (.v 4) (.v 0)) (.v 1)) (.k 1)
private noncomputable def fr77:FQ.R:=.le (.k 0) (.add (.add (.v 2) (.v 5)) (.v 0))
private noncomputable def fr78:FQ.R:=.le (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.neg (.k 64))
private noncomputable def fr79:FQ.R:=.le (.sub (.v 3) (.v 4)) (.mul 2 (.k 7))
private noncomputable def fr80:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr81:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr82:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr83:FQ.R:=.le (.neg (.k 64)) (.v 15)
private noncomputable def fr84:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr85:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr86:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 64))
private noncomputable def fr87:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr88:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 64))
private noncomputable def fr89:FQ.R:=.le (.add (.mul (-6) (.k 64)) (.mul 0 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr90:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 16))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr91:FQ.R:=.le (.sub (.v 15) (.k 64)) (.v 8)
private noncomputable def fr92:FQ.R:=.le (.k 64) (.v 15)
private noncomputable def fr93:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr94:FQ.R:=.le (.add (.mul (-12) (.k 64)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 13)
private noncomputable def fr95:FQ.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fr96:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr97:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr98:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 0)
private noncomputable def fr99:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.k 64))
private noncomputable def fr100:FQ.R:=.le (.mul 3 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr101:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 17))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr102:FQ.R:=.le (.mul (-2) (.k 64)) (.v 17)
private noncomputable def fr103:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 8)
private noncomputable def fr104:FQ.R:=.le (.k 64) (.v 16)
private noncomputable def fr105:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr106:FQ.R:=.le (.add (.mul 2 (.v 16)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def fr107:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr108:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr109:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.k 64)) (.v 0)
private noncomputable def fr111:FQ.R:=.eq (.v 0) (.k 64)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 64)) (.v 15)
private noncomputable def fr113:FQ.R:=.eq (.v 8) (.v 15)
private noncomputable def fr114:FQ.R:=.eq (.v 15) (.mul 3 (.k 64))
private noncomputable def fr115:FQ.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 8))
private noncomputable def fr116:FQ.R:=.le (.mul 4 (.k 64)) (.v 15)
private noncomputable def fr117:FQ.R:=.le (.mul 4 (.k 64)) (.v 8)
private noncomputable def fr118:FQ.R:=.le (.mul 2 (.k 64)) (.v 16)
private noncomputable def fr119:FQ.R:=.eq (.v 8) (.v 16)
private noncomputable def fr120:FQ.R:=.eq (.v 16) (.mul 3 (.k 64))
private noncomputable def fr121:FQ.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 8))
private noncomputable def fr122:FQ.R:=.le (.mul 4 (.k 64)) (.v 16)
private noncomputable def fr123:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.k 64)
private noncomputable def fr125:FQ.R:=.le (.mul 2 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr126:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 64))) (.v 13)
private noncomputable def fr127:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr128:FQ.R:=.le (.v 16) (.v 4)
private noncomputable def fr129:FQ.R:=.le (.add (.k 64) (.v 6)) (.v 4)
private noncomputable def fr130:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr131:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr132:FQ.R:=.le (.mul 5 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr133:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))
private noncomputable def fr134:FQ.R:=.le (.mul 7 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr135:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr136:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr137:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr138:FQ.R:=.le (.neg (.k 64)) (.v 18)
private noncomputable def fr139:FQ.R:=.le (.mul (-5) (.k 64)) (.v 13)
private noncomputable def fr140:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr141:FQ.R:=.le (.v 17) (.k 64)
private noncomputable def fr142:FQ.R:=.le (.mul (-2) (.k 64)) (.v 14)
private noncomputable def fr143:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 17))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr144:FQ.R:=.le (.neg (.k 64)) (.v 17)
private noncomputable def fr145:FQ.R:=.le (.v 16) (.k 64)
private noncomputable def fr146:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr147:FQ.R:=.le (.k 64) (.v 0)
private noncomputable def fr148:FQ.R:=.le (.mul 4 (.v 0)) (.v 1)
private noncomputable def fr149:FQ.R:=.le (.v 1) (.k 64)
private noncomputable def fr150:FQ.R:=.le (.mul 2 (.k 64)) (.v 12)
private noncomputable def fr151:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr152:FQ.R:=.le (.mul 2 (.k 64)) (.v 13)
private noncomputable def fr153:FQ.R:=.le (.v 17) (.mul 2 (.k 64))
private noncomputable def fr154:FQ.R:=.le (.mul 0 (.k 64)) (.v 14)
private noncomputable def fr155:FQ.R:=.le (.v 16) (.mul 2 (.k 64))
private noncomputable def fr156:FQ.R:=.le (.v 1) (.mul 2 (.k 64))
private noncomputable def fr157:FQ.R:=.le (.k 64) (.v 18)
private noncomputable def fr158:FQ.R:=.le (.mul 9 (.k 64)) (.v 13)
private noncomputable def fr159:FQ.R:=.le (.v 17) (.mul 3 (.k 64))
private noncomputable def fr160:FQ.R:=.le (.mul 3 (.k 64)) (.v 14)
private noncomputable def fr161:FQ.R:=.eq (.v 15) (.k 64)
private noncomputable def fr162:FQ.R:=.le (.k 64) (.v 17)
private noncomputable def fr163:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 64))
private noncomputable def fr164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 15))
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.add (.k 15) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr166:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr167:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr168:FQ.R:=.eq (.v 16) (.k 64)
private noncomputable def fr169:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def fr170:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def fr171:FQ.R:=.le (.v 1) (.mul 3 (.k 64))
private noncomputable def fr172:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr174:FQ.R:=.le (.sub (.v 17) (.k 64)) (.v 12)
private noncomputable def fr175:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 18)
private noncomputable def fr176:FQ.R:=.le (.mul 15 (.k 64)) (.v 14)
private noncomputable def fr177:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr178:FQ.R:=.le (.mul 4 (.k 64)) (.v 12)
private noncomputable def fr179:FQ.R:=.le (.mul 3 (.k 64)) (.v 16)
private noncomputable def fr180:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 16))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 19))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr181:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 64))) (.v 19)
private noncomputable def fr182:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 17))) (.v 14)
private noncomputable def fr183:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 18))) (.v 13)
private noncomputable def fr184:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr185:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr186:FQ.R:=.le (.sub (.v 18) (.k 64)) (.v 12)
private noncomputable def fr187:FQ.R:=.le (.sub (.v 18) (.mul 2 (.k 64))) (.v 19)
private noncomputable def fr188:FQ.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr189:FQ.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 64))
private noncomputable def fr190:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 15))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.sub (.v 16) (.k 64)) (.v 12)
private noncomputable def fr192:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 64))) (.v 18)
private noncomputable def fr193:FQ.R:=.le (.add (.mul (-4) (.k 64)) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr194:FQ.R:=.le (.add (.mul (-3) (.k 64)) (.mul 3 (.v 17))) (.v 13)
private noncomputable def fr195:FQ.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fr196:FQ.R:=.le (.mul 4 (.v 15)) (.v 12)
private noncomputable def fr197:FQ.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def fr198:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 5))
private noncomputable def fr199:FQ.R:=.le (.k 64) (.v 7)
private noncomputable def fr200:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 5)
private noncomputable def fr201:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 4))
private noncomputable def fr202:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 0 (.k 64))
private noncomputable def fr203:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 1 (.k 64))
private noncomputable def fr204:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr205:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr206:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 15)) (.v 4))
private noncomputable def fr207:FQ.R:=.le (.mul (-9) (.k 64)) (.v 13)
private noncomputable def fr208:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 64))
private noncomputable def fr209:FQ.R:=.le (.mul (-6) (.k 64)) (.v 13)
private noncomputable def fr210:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 64))
private noncomputable def fr211:FQ.R:=.le (.mul (-3) (.k 64)) (.v 13)
private noncomputable def fr212:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 5))) (.mul 5 (.k 64))
private noncomputable def fr213:FQ.R:=.le (.v 4) (.k 44)
private noncomputable def fr214:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 64))
private noncomputable def fr215:FQ.R:=.le (.mul 0 (.k 64)) (.v 13)
private noncomputable def fr216:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 22))
private noncomputable def fr217:FQ.R:=.le (.add (.k 44) (.k 1)) (.v 4)
private noncomputable def fr218:FQ.R:=.le (.mul 2 (.add (.k 22) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr219:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def fr220:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr221:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 64))
private noncomputable def fr222:FQ.R:=.le (.k 64) (.v 6)
private noncomputable def fr223:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 2)) (.mul 2 (.v 6)))) (.add (.mul 3 (.sub (.v 5) (.v 0))) (.v 3))
private noncomputable def fr224:FQ.R:=.eq (.v 4) (.sub (.add (.mul 2 (.v 6)) (.v 5)) (.v 2))
private noncomputable def fr225:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.v 3)) (.v 5))
private noncomputable def fr226:FQ.R:=.le (.v 2) (.k 42)
private noncomputable def fr227:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr228:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr229:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 21))
private noncomputable def fr230:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 4)
private noncomputable def fr231:FQ.R:=.le (.v 3) (.k 53)
private noncomputable def fr232:FQ.R:=.le (.v 9) (.k 194)
private noncomputable def fr233:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 3)
private noncomputable def fr234:FQ.R:=.le (.add (.k 194) (.k 1)) (.v 9)
private noncomputable def fr235:FQ.R:=.le (.v 3) (.k 1)
private noncomputable def fr236:FQ.R:=.le (.v 4) (.sub (.add (.mul 2 (.v 2)) (.v 0)) (.mul 4 (.v 1)))
private noncomputable def fr237:FQ.R:=.le (.sub (.v 2) (.v 3)) (.mul 2 (.k 21))
private noncomputable def fr238:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def fr239:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 17828283 (.sub (.v 0) (.v 1))) (.mul 17755068 (.v 1))) (.mul (-16677171) (.v 2))) (.mul 5355542 (.v 3))) (.mul 8424017 (.sub (.v 4) (.v 5)))) (.mul (-13778960) (.v 6))) (.mul (-916887) (.sub (.v 7) (.v 5)))) (.mul 3717934 (.v 8))) (.mul 18778975 (.v 6))) (.mul 250692 (.v 9))) (.mul 2365049 (.v 10))) (.mul (-7322535) (.v 17))) (.mul 1924587 (.v 11))) (.mul 362263 (.v 12))) (.mul 124817 (.v 18))) (.mul 76407 (.v 13))) (.mul 320761 (.v 14))) (.k 0)
private noncomputable def fr240:FQ.R:=.le (.mul (-2) (.k 64)) (.v 18)
private noncomputable def fr241:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr242:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 15)) (.v 4))
private noncomputable def fr243:FQ.R:=.eq (.v 17) (.k 64)
private noncomputable def fr244:FQ.R:=.le (.mul 2 (.add (.k 21) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr245:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr246:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def fr247:FQ.R:=.le (.v 9) (.k 184)
private noncomputable def fr248:FQ.R:=.le (.add (.k 184) (.k 1)) (.v 9)
private noncomputable def fr249:FQ.R:=.le (.v 4) (.k 1)
private noncomputable def fr250:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 3)) (.mul 2 (.v 7)))) (.add (.mul 3 (.sub (.v 6) (.v 0))) (.v 4))
private noncomputable def fr251:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 7)) (.v 6)) (.v 3))
private noncomputable def fr252:FQ.R:=.eq (.v 7) (.k 64)
private noncomputable def fr253:FQ.R:=.eq (.mul 4 (.add (.sub (.v 2) (.v 3)) (.v 5))) (.mul 6 (.k 64))
private noncomputable def fr254:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr255:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr256:FQ.R:=.le (.v 2) (.k 53)
private noncomputable def fr257:FQ.R:=.eq (.v 5) (.sub (.add (.mul 2 (.v 8)) (.v 7)) (.v 3))
private noncomputable def fr258:FQ.R:=.eq (.v 8) (.k 64)
private noncomputable def fr259:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 3)) (.v 5)) (.k 1)) (.v 4)) (.v 7)) (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr260:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 2)) (.mul 4 (.v 5))) (.v 7)) (.v 4))) (.mul 15 (.v 4))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 7))) (.mul 20 (.sub (.add (.mul 3 (.v 4)) (.v 1)) (.mul 2 (.v 0))))) (.mul 2 (.v 6))
private noncomputable def fr261:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 2)
private noncomputable def fr262:FQ.R:=.le (.v 6) (.k 194)
private noncomputable def fr263:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr264:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr265:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 15)
private noncomputable def fr266:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr267:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 2)) (.v 4)) (.k 1)) (.v 3)) (.v 5)) (.sub (.add (.mul 3 (.v 3)) (.v 1)) (.mul 2 (.v 0)))
private noncomputable def fr268:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr269:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr270:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr271:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr272:FQ.R:=.le (.mul 8 (.k 64)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr273:FQ.R:=.eq (.v 16) (.mul 2 (.k 64))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr110,fr111],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr147,fr148,fr149],[4,1,1]⟩,⟨[fr147,fr148,fr156],[4,1,1]⟩,⟨[fr147,fr148,fr171],[4,1,1]⟩]
private theorem frk1:FQ.allOk 2 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr98,fr99],[1,(-1)]⟩,⟨[fr98,fr100],[1,1]⟩,⟨[fr107,fr98],[(-1),1]⟩,⟨[fr107,fr99],[1,(-1)]⟩,⟨[fr107,fr100],[1,1]⟩,⟨[fr123,fr124],[1,1]⟩,⟨[fr123,fr98],[1,1]⟩,⟨[fr99,fr100],[1,1]⟩,⟨[fr100,fr98],[1,1]⟩,⟨[fr100,fr124],[1,1]⟩,⟨[fr100,fr99],[1,1]⟩,⟨[fr131,fr98],[1,1]⟩,⟨[fr131,fr124],[1,1]⟩,⟨[fr131,fr99],[1,1]⟩,⟨[fr133,fr98],[1,1]⟩,⟨[fr133,fr124],[1,1]⟩,⟨[fr133,fr99],[1,1]⟩]
private theorem frk2:FQ.allOk 3 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr75,fr76,fr77,fr78,fr79],[4,4,4,1,4]⟩,⟨[fr235,fr2,fr236,fr267,fr57,fr238],[2,1,1,1,(-3),1]⟩]
private theorem frk3:FQ.allOk 6 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr75,fr53,fr38,fr222,fr223,fr224,fr225,fr226],[3,3,5,6,1,(-1),1,9]⟩,⟨[fr235,fr53,fr222,fr224,fr236,fr237,fr57,fr238],[3,1,2,(-1),1,3,(-5),(-1)]⟩]
private theorem frk4:FQ.allOk 7 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr40,fr53,fr54,fr55,fr38,fr56,fr57,fr58,fr59],[5,42,(-10),1,60,2,(-42),80,80]⟩,⟨[fr3,fr63,fr22,fr75,fr198,fr199,fr200,fr201,fr202],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr63,fr22,fr75,fr198,fr199,fr200,fr201,fr203],[14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr3,fr63,fr22,fr75,fr198,fr199,fr201,fr212,fr213],[14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr249,fr250,fr251,fr252,fr253,fr254,fr255,fr256],[14,4,12,8,(-3),6,6,12]⟩]
private theorem frk5:FQ.allOk 8 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr249,fr257,fr258,fr253,fr259,fr260,fr255,fr261,fr262,fr263],[336,76,152,23,8,8,168,412,16,164]⟩]
private theorem frk6:FQ.allOk 9 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr16],[2,7435868,22965877,6748436,145831,599,3849174,501384,4730098,7507729,7507130,12543061,(-10709886),724526,249634,152814,641522]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15,fr17,fr18],[2,7435868,22965877,6748436,145831,599,501384,4730098,7507729,7507130,12543061,(-10709886),724526,249634,152814,3849174,641522]⟩,⟨[fr0,fr1,fr20,fr65,fr3,fr4,fr6,fr23,fr24,fr64,fr25,fr10,fr11,fr27,fr66,fr67,fr18],[2,7435868,724526,249634,8794256,146430,3849174,5608584,719026,167128,12967242,4986580,9604098,12968440,(-4349051),152814,641522]⟩,⟨[fr0,fr1,fr20,fr36,fr2,fr75,fr5,fr6,fr7,fr24,fr80,fr81,fr82,fr83,fr30,fr84,fr50],[3,11153802,1086789,15320093,34667562,3275752,3495397,5773761,752076,7095147,8331096,229221,(-873847),374451,962283,26016787,36049925]⟩,⟨[fr0,fr1,fr20,fr2,fr4,fr6,fr7,fr8,fr85,fr86,fr81,fr83,fr30,fr84,fr70,fr72,fr73],[4,14871736,1449052,45930556,292860,7698348,1002768,9460196,25089716,3,305628,499268,1283044,30028520,16529252,30028520,25087320]⟩,⟨[fr0,fr1,fr20,fr65,fr36,fr2,fr4,fr7,fr24,fr80,fr25,fr85,fr87,fr86,fr81,fr17,fr18],[4,14871736,1449052,499268,16370332,54647544,292860,1002768,9460196,11108128,38745508,13981588,30028520,7507133,305628,7698348,1283044]⟩,⟨[fr0,fr1,fr20,fr65,fr36,fr2,fr4,fr6,fr7,fr24,fr80,fr25,fr85,fr87,fr81,fr88,fr89],[4,14871736,1449052,499268,16370332,54647544,292860,7698348,1002768,9460196,11108128,38745508,13981588,30028520,305628,7507133,1283044]⟩]
private theorem frk7:FQ.allOk 16 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr19,fr1,fr20,fr21,fr22,fr3,fr4,fr6,fr7,fr23,fr24,fr25,fr26,fr27,fr28,fr29,fr30,fr31],[2,7435868,724526,249634,279790522,266486970,146430,3849174,501384,5554064,4730098,299841312,7507130,87616158,(-17692031),152814,641522,7507130]⟩,⟨[fr19,fr1,fr20,fr21,fr3,fr4,fr6,fr32,fr9,fr33,fr25,fr10,fr11,fr27,fr28,fr29,fr30,fr34],[18,66922812,6520734,2246706,65411321,1317870,34642566,2147407,44457785,13972652,27553939,34779947,127256957,153318589,(-52045243),1375326,5773698,2365049]⟩,⟨[fr19,fr1,fr20,fr21,fr3,fr4,fr6,fr9,fr33,fr25,fr10,fr11,fr27,fr28,fr29,fr30,fr35,fr34],[54,200768436,19562202,6740118,290719871,3953610,103927698,68951145,67686840,134199585,65686515,429013825,464250581,(-164725357),4125978,17321094,2147407,7095147]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr2,fr4,fr6,fr37,fr8,fr38,fr25,fr10,fr28,fr29,fr30,fr35,fr39],[4,14871736,1449052,499268,6736716,26510232,292860,7698348,40131236,9460196,9973160,26707004,20000840,(-19984371),305628,1283044,334256,45145076]⟩,⟨[fr19,fr1,fr20,fr21,fr22,fr2,fr3,fr40,fr4,fr6,fr37,fr24,fr11,fr28,fr29,fr30,fr41,fr42],[2,7435868,724526,249634,1281918,4915454,16804574,4986580,146430,3849174,2506920,7507130,27586378,(-5184691),152814,641522,2777032,250692]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr2,fr4,fr6,fr37,fr8,fr38,fr43,fr10,fr11,fr28,fr29,fr30,fr44],[2,7435868,724526,249634,3759182,4061187,146430,3849174,7520760,4730098,9146153,5868107,9146153,7531018,(-5184691),152814,641522,250692]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr3,fr14,fr4,fr6,fr9,fr24,fr11,fr28,fr29,fr30,fr41,fr45,fr46],[2,7435868,724526,249634,4913058,6781686,2396,146430,3849174,6236446,7507130,20068014,(-5184691),152814,641522,2777032,3759182,250692]⟩,⟨[fr19,fr1,fr20,fr21,fr4,fr6,fr37,fr24,fr25,fr28,fr29,fr30,fr41,fr47,fr48,fr49,fr50,fr51],[58,215640172,21011254,7239386,4246470,111626046,1056787171,217706770,717032185,(-241950349),4431606,18604138,80533928,16429499,621969058,18318862,250243733,257572749]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr2,fr4,fr6,fr37,fr24,fr28,fr29,fr30,fr35,fr41,fr47,fr50,fr52],[300,1115380200,108678900,37445100,3951910655,250974810,21964500,577376100,3421286130,1126069500,(-765220340),22922100,96228300,2496662,416554800,33858807,5003151300,750031500]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr3,fr4,fr6,fr37,fr24,fr11,fr28,fr29,fr30,fr41,fr47,fr48,fr60],[150,557690100,54339450,18722550,596276034,1632100370,10982250,288688050,95840,563034750,2066838010,(-200844805),11461050,48114150,208277400,1198,1126045540,37601404]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr3,fr4,fr6,fr37,fr8,fr38,fr10,fr28,fr29,fr30,fr35,fr47,fr61],[590,2193581060,213735170,73642030,5401232460,5868107530,43196850,1135506330,840141660,1395378910,11278431720,7853819210,(-1341476825),45080130,189248990,37601404,17552034,4903695310]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr4,fr6,fr37,fr8,fr9,fr24,fr25,fr10,fr11,fr28,fr29,fr30,fr62],[2,7435868,724526,249634,18702316,146430,3849174,17548440,4489530,2733858,240568,13786862,7266562,2517178,(-5184691),152814,641522,250692]⟩,⟨[fr19,fr1,fr20,fr21,fr3,fr63,fr4,fr32,fr24,fr64,fr10,fr11,fr26,fr27,fr28,fr29,fr17,fr18],[14,52051076,5071682,1747438,221601608,70673268,1025010,701073,10641766,936205,47525374,144678993,701073,6318043,(-29508593),1069698,26944218,4490654]⟩,⟨[fr19,fr1,fr20,fr21,fr3,fr63,fr4,fr6,fr32,fr9,fr33,fr10,fr11,fr27,fr68,fr69,fr34,fr18],[18,66922812,6520734,2246706,120519199,27553939,1317870,34642566,2147407,44457785,13972652,34779947,154810896,125764650,52045243,1375326,2365049,5773698]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr4,fr6,fr37,fr9,fr24,fr64,fr25,fr68,fr69,fr41,fr39,fr50,fr18],[4,14871736,1449052,499268,19208196,292860,7698348,45145076,9973160,17019796,334256,25934484,19984371,305628,15581744,45145076,40774200,1283044]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr4,fr6,fr8,fr64,fr68,fr69,fr39,fr70,fr71,fr72,fr73,fr74,fr18],[4,14871736,1449052,499268,19210592,292860,7698348,1438052,334256,19984371,305628,45145076,66708684,45145076,34039592,55115840,100263312,1283044]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr3,fr4,fr6,fr37,fr8,fr24,fr10,fr11,fr27,fr68,fr69,fr42,fr18],[2,7435868,724526,249634,4915454,14240738,146430,3849174,2506920,2209548,2520550,4986580,21317880,6268498,5184691,152814,250692,641522]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr2,fr3,fr4,fr6,fr37,fr8,fr38,fr10,fr11,fr68,fr69,fr44,fr18],[2,7435868,724526,249634,3759182,9929294,11736214,146430,3849174,7520760,4730098,15014260,15014260,7531018,5184691,152814,250692,641522]⟩,⟨[fr19,fr1,fr20,fr21,fr2,fr3,fr14,fr4,fr6,fr9,fr24,fr11,fr68,fr69,fr41,fr45,fr46,fr18],[2,7435868,724526,249634,4913058,6781686,2396,146430,3849174,6236446,7507130,20068014,5184691,152814,2777032,3759182,250692,641522]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr2,fr4,fr6,fr37,fr8,fr38,fr64,fr25,fr10,fr68,fr69,fr47,fr18],[300,1115380200,108678900,37445100,386405805,2961588356,21964500,577376100,2708704560,649594812,568227336,2496662,2152825020,1425163140,765220340,22922100,33858807,96228300]⟩,⟨[fr19,fr1,fr20,fr21,fr36,fr2,fr4,fr6,fr37,fr8,fr38,fr25,fr10,fr11,fr68,fr69,fr62,fr18],[2,7435868,724526,249634,5467716,13234600,146430,3849174,17548440,4730098,4986580,8319146,10000420,2517178,5184691,152814,250692,641522]⟩,⟨[fr90,fr20,fr21,fr2,fr63,fr4,fr5,fr6,fr7,fr8,fr24,fr80,fr91,fr92,fr93,fr94,fr95,fr89],[1,362263,124817,20652668,11677144,73212,3,1924587,250692,1747694,617355,6272420,3717934,11409665,5000015,76407,7507133,320761]⟩,⟨[fr90,fr20,fr21,fr2,fr63,fr75,fr5,fr6,fr7,fr24,fr96,fr91,fr92,fr93,fr94,fr95,fr97,fr18],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,11153802,46773835,15000045,229221,28793819,1568105,962283]⟩,⟨[fr90,fr20,fr2,fr75,fr5,fr6,fr7,fr8,fr24,fr96,fr91,fr92,fr93,fr28,fr69,fr108,fr18,fr95],[3,1086789,20873788,6052784,6272429,5773761,752076,805328,6289819,9941752,11153802,46773835,15000045,(-880442),229221,374451,962283,28793819]⟩,⟨[fr90,fr20,fr21,fr2,fr63,fr75,fr5,fr6,fr7,fr24,fr96,fr93,fr28,fr69,fr112,fr95,fr113,fr18],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,15000045,(-880442),229221,46773835,28793819,(-11153802),962283]⟩,⟨[fr90,fr20,fr21,fr2,fr63,fr75,fr5,fr6,fr7,fr24,fr96,fr93,fr28,fr69,fr95,fr114,fr115,fr18],[3,1086789,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,15000045,(-880442),229221,28793819,(-43055901),3717934,962283]⟩,⟨[fr90,fr20,fr21,fr36,fr2,fr75,fr5,fr6,fr7,fr24,fr96,fr93,fr28,fr69,fr95,fr116,fr117,fr18],[3,1086789,374451,1610656,22484444,6052784,6272429,5773761,752076,7095147,8331096,16610701,(-880442),229221,28793819,35620033,11153802,962283]⟩,⟨[fr90,fr21,fr2,fr63,fr75,fr5,fr6,fr7,fr24,fr96,fr91,fr92,fr93,fr125,fr126,fr13,fr18,fr95],[3,374451,22484444,1610656,6052784,6272429,5773761,752076,7095147,8331096,11153802,46773835,15000045,1568105,229221,1086789,962283,28793819]⟩,⟨[fr90,fr1,fr3,fr5,fr6,fr7,fr24,fr96,fr93,fr136,fr137,fr161,fr150,fr104,fr158,fr160,fr165,fr166],[1,3717934,74445576,73215,1924587,250692,2365049,2777032,27674859,(-44439825),15094499,7322535,362263,124817,76407,320761,22674844,39230713]⟩,⟨[fr90,fr1,fr22,fr2,fr4,fr6,fr7,fr24,fr136,fr161,fr150,fr104,fr158,fr160,fr165,fr167,fr50,fr41],[1,3717934,12507145,17755068,73215,1924587,250692,3753565,916887,7322535,362263,124817,76407,320761,7507130,6272429,16677171,1388516]⟩,⟨[fr90,fr1,fr22,fr2,fr4,fr6,fr7,fr23,fr136,fr161,fr150,fr104,fr158,fr160,fr165,fr167,fr50,fr170],[1,3717934,12507145,17755068,73215,1924587,250692,7507130,916887,7322535,362263,124817,76407,320761,7507130,6272429,16677171,2365049]⟩,⟨[fr90,fr1,fr2,fr75,fr5,fr6,fr7,fr8,fr93,fr136,fr161,fr150,fr104,fr158,fr160,fr165,fr70,fr72],[3,11153802,78461426,6052784,6272429,5773761,752076,7095147,43793864,(-3521768),21967605,1086789,374451,229221,962283,28793819,(-18852067),22521390]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr90,fr1,fr22,fr2,fr177,fr4,fr6,fr7,fr24,fr172,fr93,fr136,fr173,fr161,fr178,fr179,fr158,fr176],[6,22307604,15905290,74659538,6272429,439290,11547522,1504152,14190294,8331096,14094800,(-7043536),42984113,43935210,2173578,748902,458442,1924566]⟩]
private theorem frk9:FQ.allOk 17 frc9=true:=by decide +kernel
@[reducible] private noncomputable def frc10:List FQ.C:=[⟨[fr101,fr20,fr102,fr2,fr3,fr75,fr5,fr6,fr7,fr8,fr38,fr33,fr103,fr104,fr93,fr105,fr94,fr106,fr89],[10,3622630,1248170,107971052,101231982,39371826,40103976,19245870,2506920,23650490,97691614,57587638,37179340,79129266,50000150,4370923,764070,57587638,3207610]⟩,⟨[fr101,fr20,fr102,fr2,fr3,fr14,fr75,fr5,fr6,fr7,fr8,fr33,fr103,fr104,fr93,fr105,fr94,fr106,fr18],[30,10867890,3744510,323913156,206004332,97691614,118115478,120311928,57737610,7520760,70951470,75071300,111538020,237387798,150000450,13112769,2292210,172762914,9622830]⟩,⟨[fr101,fr20,fr22,fr2,fr3,fr75,fr5,fr6,fr7,fr8,fr38,fr33,fr103,fr104,fr28,fr69,fr109,fr18,fr106],[10,3622630,50000150,57970902,51231832,39371826,40103976,19245870,2506920,23650490,97691614,57587638,37179340,79129266,6663133,764070,1248170,3207610,57587638]⟩,⟨[fr101,fr20,fr102,fr22,fr2,fr3,fr14,fr75,fr5,fr6,fr7,fr8,fr33,fr28,fr69,fr118,fr106,fr119,fr18],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,237387798,172762914,(-111538020),9622830]⟩,⟨[fr101,fr20,fr102,fr22,fr2,fr3,fr14,fr75,fr5,fr6,fr7,fr8,fr33,fr28,fr69,fr106,fr120,fr121,fr18],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,172762914,(-200208458),37179340,9622830]⟩,⟨[fr101,fr20,fr102,fr22,fr2,fr3,fr14,fr75,fr5,fr6,fr7,fr8,fr33,fr28,fr69,fr106,fr122,fr117,fr18],[30,10867890,3744510,150000450,173912706,56003882,97691614,118115478,120311928,57737610,7520760,70951470,75071300,19989399,2292210,172762914,125849778,111538020,9622830]⟩,⟨[fr101,fr102,fr2,fr75,fr6,fr7,fr24,fr33,fr103,fr104,fr93,fr127,fr128,fr129,fr125,fr126,fr13,fr18,fr106],[24,2995608,460405536,41431478,46190088,6016608,56761176,22216256,89230416,94757036,205281296,43188638,136834948,42092298,16040237,1833768,8694312,7698264,22216256]⟩,⟨[fr101,fr20,fr102,fr2,fr63,fr4,fr6,fr32,fr24,fr96,fr33,fr103,fr93,fr128,fr129,fr130,fr126,fr68,fr18],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,152814,4138981,641522]⟩,⟨[fr101,fr20,fr102,fr2,fr63,fr4,fr6,fr32,fr24,fr96,fr33,fr103,fr93,fr128,fr129,fr130,fr132,fr29,fr18],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,3680539,152814,641522]⟩,⟨[fr101,fr20,fr102,fr2,fr63,fr4,fr6,fr32,fr24,fr96,fr33,fr103,fr93,fr128,fr129,fr130,fr134,fr69,fr18],[2,724526,249634,48770278,12502110,146430,3849174,501384,4730098,4049912,501384,7435868,16300936,7209202,5799522,18561466,3680539,152814,641522]⟩,⟨[fr143,fr1,fr2,fr4,fr6,fr7,fr8,fr24,fr96,fr92,fr93,fr136,fr137,fr13,fr144,fr145,fr139,fr146,fr142],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,28793819,458442,28793819,1924566]⟩,⟨[fr143,fr1,fr2,fr4,fr6,fr7,fr8,fr24,fr96,fr92,fr93,fr136,fr137,fr13,fr144,fr139,fr146,fr145,fr142],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,458442,28793819,28793819,1924566]⟩,⟨[fr143,fr1,fr2,fr4,fr6,fr7,fr8,fr24,fr96,fr92,fr93,fr136,fr137,fr155,fr150,fr109,fr152,fr146,fr154],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,28793819,2173578,748902,458442,28793819,1924566]⟩,⟨[fr143,fr1,fr2,fr4,fr6,fr7,fr8,fr24,fr96,fr92,fr93,fr136,fr137,fr150,fr109,fr152,fr146,fr155,fr154],[6,22307604,41308286,439290,11547522,1504152,1610656,12579638,19883504,71240066,30000090,(-32133252),12544858,2173578,748902,458442,28793819,28793819,1924566]⟩,⟨[fr143,fr1,fr36,fr5,fr6,fr7,fr24,fr96,fr93,fr136,fr137,fr161,fr150,fr162,fr158,fr146,fr163,fr160,fr164],[6,22307604,48190200,439290,11547522,1504152,14190294,16662192,33221402,(-31254672),12105568,43935210,2173578,748902,458442,51278263,51278263,1924566,44968888]⟩,⟨[fr101,fr1,fr22,fr2,fr4,fr6,fr23,fr33,fr136,fr168,fr150,fr162,fr158,fr160,fr165,fr167,fr50,fr34,fr169],[1,3717934,8746765,17755068,73215,1924587,1239830,1253460,5930727,7322535,362263,124817,76407,320761,2493290,21313949,15423711,250692,2147407]⟩,⟨[fr101,fr1,fr102,fr3,fr75,fr5,fr6,fr7,fr24,fr33,fr104,fr93,fr204,fr205,fr206,fr66,fr13,fr207,fr18],[6,22307604,748902,157913136,85012930,5860972,11547522,1504152,14190294,5554064,46764166,69795714,39795624,53985526,(-45349688),14794985,2173578,458442,1924566]⟩,⟨[fr101,fr1,fr20,fr102,fr22,fr2,fr3,fr75,fr6,fr7,fr8,fr24,fr33,fr104,fr204,fr206,fr208,fr209,fr154],[10,37179340,3622630,1248170,90104126,17866926,11127856,79475802,19245870,2506920,12340333,11310157,17483662,41949926,40103976,(-57587638),6663133,764070,3207610]⟩,⟨[fr101,fr1,fr22,fr2,fr3,fr75,fr6,fr7,fr8,fr24,fr33,fr104,fr204,fr206,fr210,fr13,fr144,fr211,fr160],[10,37179340,90104126,17866926,11127856,79475802,19245870,2506920,12340333,11310157,17483662,41949926,40103976,(-57587638),6663133,3622630,1248170,764070,3207610]⟩,⟨[fr101,fr1,fr20,fr2,fr14,fr75,fr6,fr7,fr24,fr33,fr104,fr204,fr206,fr214,fr109,fr215,fr142,fr216,fr217],[24,89230416,8694312,49842944,16263372,187260764,46190088,6016608,56761176,22216256,90236340,94508962,(-132988590),15121229,2995608,1833768,7698264,214509322,223212224]⟩,⟨[fr101,fr1,fr20,fr22,fr2,fr75,fr5,fr6,fr7,fr24,fr33,fr93,fr206,fr168,fr214,fr109,fr215,fr142,fr218],[9,33461406,3260367,62110265,151057757,20935384,21594319,17321283,2256228,21285441,8331096,55386167,(-8331096),49240623,(-1252810),1123353,687663,2886849,72496297]⟩,⟨[fr101,fr1,fr102,fr22,fr2,fr4,fr6,fr32,fr33,fr93,fr219,fr206,fr220,fr168,fr221,fr13,fr29,fr18,fr34],[54,200768436,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,(-156135729),19562202,4125978,17321094,7095147]⟩,⟨[fr101,fr1,fr102,fr4,fr6,fr24,fr206,fr168,fr221,fr13,fr29,fr18,fr41,fr227,fr228,fr229,fr230,fr50,fr231],[4,14871736,499268,292860,7698348,15014260,29994912,89279964,(-12827109),1449052,305628,1283044,5554064,24981072,501384,69962204,114944116,41727612,9830908]⟩,⟨[fr101,fr1,fr102,fr36,fr14,fr4,fr6,fr24,fr168,fr13,fr29,fr221,fr18,fr41,fr228,fr229,fr50,fr232,fr233],[28,104102152,3494876,123268420,118367120,2050020,53888436,105099820,205030980,10143364,2139396,6418209,8981308,38878448,11836712,263268840,466960788,16654048,649096492]⟩,⟨[fr101,fr1,fr102,fr14,fr4,fr6,fr24,fr206,fr168,fr221,fr13,fr29,fr18,fr41,fr227,fr229,fr230,fr50,fr234],[2,7435868,249634,22965278,146430,3849174,7507130,(-5210210),4224650,(-2677771),724526,152814,641522,2777032,17755068,45510166,32348938,15599274,501384]⟩,⟨[fr101,fr1,fr102,fr4,fr6,fr24,fr93,fr206,fr168,fr221,fr13,fr29,fr18,fr41,fr246,fr228,fr244,fr50,fr247],[62,230511908,7738654,4539330,119324394,232721030,170198730,951000624,2355998418,(-385633031),22460306,4737234,19887182,86087992,648378494,30262213,508576294,863785872,44981522]⟩,⟨[fr101,fr1,fr102,fr22,fr2,fr4,fr6,fr24,fr206,fr168,fr221,fr13,fr29,fr18,fr41,fr246,fr244,fr50,fr248],[2,7435868,249634,25014290,35510136,146430,3849174,7507130,6272429,27189928,(-2677771),724526,152814,641522,2777032,6272429,21286689,33354342,501384]⟩,⟨[fr101,fr1,fr102,fr2,fr4,fr6,fr8,fr93,fr206,fr168,fr221,fr13,fr29,fr18,fr228,fr244,fr70,fr71,fr72],[2,7435868,249634,85112758,146430,3849174,4730098,60131686,22572538,59790146,(-5184691),724526,152814,641522,250692,50131656,(-26777344),20065618,15014260]⟩,⟨[fr101,fr1,fr102,fr36,fr2,fr4,fr6,fr24,fr206,fr168,fr221,fr13,fr29,fr18,fr41,fr264,fr50,fr233,fr265],[1,3717934,124817,13825,17504376,73215,1924587,3753565,(-2500105),2322325,1480978,362263,76407,320761,1388516,125346,19184091,16293294,1246645]⟩,⟨[fr101,fr1,fr102,fr2,fr14,fr4,fr6,fr24,fr104,fr206,fr221,fr13,fr29,fr18,fr41,fr266,fr50,fr233,fr234],[16,59486944,1997072,364081328,40056980,1171440,30793392,60057040,42953640,(-80057100),33681853,5796208,1222512,5132176,22216256,40000120,306834856,220416084,4011072]⟩,⟨[fr101,fr1,fr102,fr22,fr3,fr4,fr6,fr24,fr93,fr219,fr206,fr168,fr221,fr13,fr29,fr18,fr41,fr268,fr269],[2,7435868,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,(-7691611),724526,152814,641522,2777032,10000420,501384]⟩,⟨[fr101,fr1,fr20,fr102,fr22,fr2,fr4,fr6,fr32,fr33,fr93,fr219,fr206,fr220,fr168,fr134,fr67,fr34,fr18],[54,200768436,19562202,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,156135729,4125978,7095147,17321094]⟩]
private theorem frk10:FQ.allOk 18 frc10=true:=by decide +kernel
@[reducible] private noncomputable def frc11:List FQ.C:=[⟨[fr101,fr1,fr20,fr102,fr22,fr2,fr3,fr4,fr6,fr24,fr206,fr220,fr168,fr134,fr67,fr41,fr246,fr228,fr18],[2,7435868,724526,249634,6644964,11625586,20067602,146430,3849174,7507130,5861986,13355486,26369042,5184691,152814,2777032,3355066,250692,641522]⟩,⟨[fr101,fr1,fr20,fr102,fr2,fr4,fr6,fr24,fr93,fr219,fr220,fr270,fr168,fr134,fr67,fr41,fr271,fr264,fr18],[4,14871736,1449052,499268,24020457,292860,7698348,15014260,9203623,1671280,17506426,7533266,52738084,10369382,305628,5554064,2492963,501384,1283044]⟩,⟨[fr101,fr1,fr20,fr102,fr22,fr3,fr4,fr6,fr24,fr93,fr219,fr206,fr168,fr134,fr67,fr41,fr268,fr269,fr18],[2,7435868,724526,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,7691611,152814,2777032,10000420,501384,641522]⟩,⟨[fr101,fr1,fr20,fr102,fr22,fr2,fr4,fr6,fr32,fr33,fr93,fr219,fr206,fr220,fr168,fr69,fr272,fr34,fr18],[54,200768436,19562202,6740118,188100722,242494041,3953610,103927698,6442221,111477850,394715752,270897708,743133230,98593408,798092518,4125978,156135729,7095147,17321094]⟩,⟨[fr101,fr1,fr20,fr102,fr22,fr2,fr3,fr4,fr6,fr24,fr206,fr220,fr168,fr69,fr272,fr41,fr246,fr228,fr18],[2,7435868,724526,249634,6644964,11625586,20067602,146430,3849174,7507130,5861986,13355486,26369042,152814,5184691,2777032,3355066,250692,641522]⟩,⟨[fr101,fr1,fr20,fr102,fr2,fr4,fr6,fr24,fr93,fr219,fr220,fr270,fr168,fr69,fr272,fr41,fr271,fr264,fr18],[4,14871736,1449052,499268,24020457,292860,7698348,15014260,9203623,1671280,17506426,7533266,52738084,305628,10369382,5554064,2492963,501384,1283044]⟩,⟨[fr101,fr1,fr20,fr102,fr22,fr3,fr4,fr6,fr24,fr93,fr219,fr206,fr168,fr69,fr272,fr41,fr268,fr269,fr18],[2,7435868,724526,249634,24955670,1786404,146430,3849174,7507130,35140746,20040606,52628318,39739282,152814,7691611,2777032,10000420,501384,641522]⟩,⟨[fr101,fr20,fr102,fr22,fr2,fr3,fr75,fr6,fr7,fr8,fr24,fr33,fr204,fr206,fr220,fr273,fr119,fr211,fr30],[3,1086789,374451,23033358,14688464,12666743,15846981,5773761,752076,1703160,5391987,3912472,8033313,(-11945785),6663133,(-13077767),(-11153802),229221,962283]⟩,⟨[fr101,fr20,fr102,fr22,fr2,fr3,fr75,fr6,fr7,fr8,fr24,fr33,fr204,fr206,fr220,fr120,fr121,fr211,fr30],[3,1086789,374451,23033358,14688464,12666743,15846981,5773761,752076,1703160,5391987,3912472,8033313,(-11945785),6663133,(-9359833),3717934,229221,962283]⟩,⟨[fr101,fr20,fr102,fr22,fr2,fr75,fr6,fr7,fr8,fr24,fr33,fr219,fr204,fr206,fr220,fr122,fr117,fr211,fr30],[42,15215046,5242314,347800498,180305010,221857734,80832654,10529064,61844469,37487589,80108094,25333486,112466382,(-116574018),42616890,26935510,156153228,3209094,13471962]⟩]
private theorem frk11:FQ.allOk 18 frc11=true:=by decide +kernel
@[reducible] private noncomputable def frc12:List FQ.C:=[⟨[fr135,fr1,fr22,fr2,fr3,fr14,fr4,fr6,fr7,fr8,fr33,fr104,fr136,fr137,fr13,fr138,fr139,fr140,fr141,fr142],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[fr135,fr1,fr22,fr2,fr3,fr14,fr4,fr6,fr7,fr8,fr33,fr104,fr136,fr137,fr150,fr151,fr152,fr140,fr153,fr154],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[fr135,fr1,fr22,fr2,fr3,fr14,fr4,fr6,fr7,fr8,fr33,fr104,fr136,fr137,fr150,fr157,fr158,fr140,fr159,fr160],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,21735780,7489020,4584420,86381457,86381457,19245660]⟩,⟨[fr135,fr1,fr22,fr2,fr3,fr14,fr4,fr6,fr7,fr8,fr33,fr104,fr136,fr137,fr159,fr150,fr157,fr158,fr140,fr160],[60,223076040,300000900,343432512,112007764,195383228,4392900,115475220,15041520,141902940,150142600,251699556,(-321332520),240623856,86381457,21735780,7489020,4584420,86381457,19245660]⟩,⟨[fr135,fr1,fr22,fr2,fr14,fr75,fr5,fr6,fr7,fr8,fr33,fr172,fr136,fr173,fr174,fr175,fr168,fr158,fr140,fr176],[24,89230416,120000360,145191663,43628742,64008832,65765992,46190088,6016608,56761176,3130938,85389153,2998976,67028599,8694312,2995608,82221480,1833768,11689920,7698264]⟩,⟨[fr190,fr36,fr2,fr4,fr6,fr7,fr24,fr96,fr91,fr93,fr136,fr137,fr191,fr192,fr112,fr193,fr194,fr146,fr163,fr195],[6,3221312,44529598,439290,11547522,1504152,14190294,16662192,22307604,33221402,(-32133252),12544858,2173578,748902,10960146,1924566,458442,27418493,20646881,1375326]⟩,⟨[fr190,fr22,fr2,fr177,fr4,fr6,fr7,fr24,fr80,fr136,fr137,fr173,fr192,fr112,fr193,fr194,fr196,fr197,fr195,fr113],[30,150000450,330725910,13232997,2196450,57737610,7520760,70951470,83310960,(-24423312),8487976,233181613,3744510,54800730,9622830,2292210,10867890,22990170,6876630,(-111538020)]⟩,⟨[fr190,fr22,fr2,fr177,fr4,fr6,fr7,fr24,fr80,fr136,fr137,fr173,fr192,fr193,fr194,fr196,fr197,fr195,fr114,fr115],[30,150000450,330725910,13232997,2196450,57737610,7520760,70951470,83310960,(-24423312),8487976,233181613,3744510,9622830,2292210,10867890,22990170,6876630,(-17621390),37179340]⟩,⟨[fr190,fr2,fr40,fr75,fr5,fr6,fr7,fr24,fr172,fr91,fr93,fr136,fr173,fr175,fr193,fr194,fr146,fr196,fr195,fr117],[3,39528699,13684035,6052784,6272429,5773761,752076,7095147,4165548,5673729,15000045,(-3521768),4970876,374451,962283,229221,1924566,1086789,1062114,5480073]⟩,⟨[fr239,fr1,fr240,fr22,fr2,fr4,fr6,fr24,fr241,fr242,fr243,fr221,fr13,fr29,fr18,fr41,fr228,fr244,fr50,fr245],[2,7435868,249634,60131686,24981072,146430,3849174,7507130,20065618,22572538,59790146,(-5184691),724526,152814,641522,2777032,250692,50131656,33354342,20065618]⟩]
private theorem frk12:FQ.allOk 19 frc12=true:=by decide +kernel
@[reducible] private noncomputable def frc13:List FQ.C:=[⟨[fr180,fr22,fr2,fr3,fr14,fr75,fr5,fr6,fr7,fr8,fr33,fr172,fr103,fr137,fr174,fr181,fr118,fr182,fr183,fr140,fr184],[9,45000135,50208981,9596785,29634956,23441004,24099939,17321283,2256228,21285441,19246672,4912077,33461406,11011224,3260367,1123353,65321847,2886849,687663,10157418,2062989]⟩,⟨[fr180,fr22,fr2,fr14,fr75,fr5,fr6,fr7,fr8,fr38,fr33,fr172,fr103,fr137,fr174,fr181,fr118,fr182,fr183,fr140,fr185],[3,15000045,14902559,6659059,7813668,8033313,5773761,752076,7095147,7824011,6884165,4846453,11153802,2753524,1086789,374451,19023297,962283,229221,3385806,687663]⟩,⟨[fr180,fr22,fr2,fr75,fr5,fr6,fr7,fr8,fr38,fr33,fr103,fr93,fr136,fr186,fr187,fr118,fr182,fr183,fr188,fr189,fr184],[6,20229352,32979040,17835976,18275266,11547522,1504152,14190294,6530892,17191224,22307604,9770738,4417280,2173578,748902,28151370,1924566,458442,14467799,10618667,4297806]⟩,⟨[fr180,fr22,fr2,fr75,fr5,fr6,fr7,fr8,fr38,fr33,fr172,fr103,fr136,fr173,fr186,fr187,fr118,fr182,fr183,fr188,fr184],[6,30000090,28093671,17835976,18275266,11547522,1504152,14190294,39234822,17191224,16351965,22307604,4417280,4885369,2173578,748902,28151370,1924566,458442,3849132,4297806]⟩]
private theorem frk13:FQ.allOk 20 frc13=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem mixG64_aux_2_63:MixRules62 .aux 64 ⟨17828283,17755068,-16677171,5355542,8424017,-13778960,-916887,0,3717934,18778975,250692,2365049,-7322535,1924587,362263,124817,76407⟩ 320761:=by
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 0 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 re ezr erz z0x0 z0x1 z0x2 z0x3 d0x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 1 ζ h.q.hc h.q.hi h.q.hv.1 h.bi h.so h.pay.pos h.pay.pole.1 re ezr erz z0x0 z0x1 z0x2 z0x3 d0x3 d0x4
  ·rcases compatibleZero67x1 (mix) z0x0 (by decide) with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.pay.pos um ut ez az hz.hw z0x0 z0x1 d0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.floor re av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
    ·rcases h.zeros60 with ⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz re av ez ezr erz hz.hw z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr z0x0 z0x1 d0x1 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ue ezr erz z0x0 z0x1 d0x1 d2x3
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x1 d2x0 d2x2 d2x3
     ·rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·rcases step53 p (219) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 a (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ζ h.q.hc h.q.hL h.q.hX h.bi h.cz h.limit ut ez z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit ut z0x0 z0x1 d0x1 d1x0 d2x0 d2x3 d5x0 d6x0
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 0 h.q.he.1 h.q.hv.2 z0x0 d2x3 d3x0 d4x0 d5x0 d5x1 vr
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit ut erz z0x0 z0x1 d0x1 d2x0 d2x3 d3x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr z0x0 z0x1 d0x1 d1x0 d2x3 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.limit h.pay.pole.1 re ut ez ezr erz z0x0 z0x1 d0x1 d2x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.pay.floor ut rb ezr erz az hz.hw z0x0 z0x1 d0x1 d0x2
  ·obtain ⟨d0x0,d0x1⟩:=compatibleZero67x2 (mix) z0x0 (by decide)
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz um ut rb ez ezr erz hz.hw z0x0 z0x1 d0x1
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor re av ezr erz hz.hw z0x0 z0x1 d0x1 d1x1
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.limit re ut rb ez z0x0 z0x1 d0x0 d0x1 d1x0 d2x1
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     obtain ⟨d2x0,d2x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 rb z0x0 z0x1 d0x1 d1x0 d1x1 d1x5 ve vr d2x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 16 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.q.hv.1 h.bi h.cz h.limit h.pay.pole.1 un ezr erz z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 18 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.bi h.cz re ut erz z0x0 z0x1 d0x0 d0x2 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 19 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un rb ez ezr z0x0 z0x1 d0x3 d1x1
   ·obtain ⟨d1x0,d1x1⟩:=compatibleZero67x3 (mix) z0x0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 20 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.limit h.pay.pole.1 un ez ezr erz z0x0 z0x1 d0x3 d1x1
  ·rcases compatibleZero67x4 (mix) z0x0 (by decide) with ⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 0 h.q.hv.1 ez kwz z0x0 d1x0
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk z0x1 d0x0 d0x1 d0x2 d1x0 d2x0
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 4 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz z0x0 z0x1 d0x1 d0x2 d1x0 d2x0 d2x5 ve
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.pay.pos ut uk ez kz kwz z0x0 z0x1 d0x1 d0x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uk ez kz kwz z0x1 d0x0 d0x1

 ·intro k r e w a H G c b v i p T u z L xT yT yW h lev hb0 hg ie hw hf hp cost mix
  have nhp:=hp
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[TSpec62,auxSpec] at mix
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 21 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut uk cm hg ie z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 22 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x1 d0x0 d1x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 0 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x0 z0x1 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 1 ζ h.q.hL h.q.hX h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie z0x0 z0x1 d0x0 d1x2
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 0 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 1 z0x0 d1x0
  ·rcases h.far1 hg more z0x0 with d0x0|d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d1x0
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 23 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg z0x0 z0x1 d0x0 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d1x0
   ·rcases hf with d1x0|d1x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 24 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 25 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 26 ζ h.q.hL h.q.hX h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos ut uv ie z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 d0x0 d2x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d0x0 d1x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 4 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
     ·rcases costs53 mix nhp with ⟨d3x0,d3x1⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1,d3x2⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 2 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 5 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av z0x0 z0x1 d1x0 d2x0 d2x1 d3x2
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 3 z0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 4 z0x0 d3x0
  ·rcases hp with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d0x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 6 z0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 5 z0x0 d1x1
    ·rcases hf with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 27 ζ h.q.hX h.q.hi h.q.hv.2 h.b0 h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x2 d0x1 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 6 ζ h.q.hX h.q.hi h.b0 h.cz h.pay.pos ut av cm hg ie ef gr her z0x0 z0x2 d0x1 d1x2 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 7 d0x0 d1x0
   ·rcases costs53 mix nhp with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1,d1x2⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 8 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 9 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 10 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 7 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x2 d0x0 d1x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 11 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 12 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 13 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 8 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x2 d0x1
  ·rcases costs53 mix nhp with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1,d0x2⟩|⟨d0x0,d0x1⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 14 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 15 z0x0 d0x1
   ·exact Int.not_lt.mp fun ζ=>FQ.f3 frk2 16 z0x0 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 9 ζ h.q.hL h.q.hX h.q.hi h.q.hv.2 h.bi h.cz h.pay.floor ut uv av cm ie gr her hw z0x0 z0x1 d0x1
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
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs hL hX wax1 d0x0 d2x0 d2x1
     ·obtain ⟨d2x0,d2x1⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 10 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax0 wax1 d1x0 d2x1
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 11 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax1 d0x0 d3x0 d3x1
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 11 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs hL hX wax1 d0x0 d3x0 d3x1
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 0 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 12 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax0 wax1 wax2 wax3 d1x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 13 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 13 ζ h.q.hc h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hs wax1 wax2 wax3 d0x0 d3x0 d3x3
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 1 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
     ·obtain ⟨d2x0,d2x1,d2x2,d2x3⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax1 wax2 wax3 d0x0 d2x0 d2x3
    ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 3 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos h.pay.pole.1 av hg hk hs wax0 wax1 wax2 wax3 d2x0 d3x3
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       rcases splitGap53 h.q.hp (by decide) (15) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 14 ζ h.q.hc h.q.he.2 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d0x0 d1x0 d3x3 d4x0
       ·rcases step53 k (10) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 28 ζ h.q.hc h.q.hv.1 h.so h.cz h.pay.pos ut uv ie hk hs g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0
        ·rcases h.vCases with d6x0|⟨d6x0,d6x1,d6x2,d6x3,d6x4,d6x5⟩
         ·rcases h.fix with d7x0|⟨d7x0,d7x1,d7x2⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 29 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x0
          ·rcases step53 T (2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 15 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz um av hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d7x2 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 30 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d5x0 d6x0 d8x0
         ·have vr:=hv d6x0
          exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 31 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ie hk g0x0 wax1 wax2 wax3 d3x3 d4x0 d6x0 d6x5
     ·rcases nu with d2x0|d2x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
      ·obtain ⟨d3x0,d3x1,d3x2,d3x3⟩:=eqn2
       exact Int.not_lt.mp fun ζ=>FQ.f2 frk1 2 hg d1x1 d3x0
   ·rcases nu2 with d0x0|d0x0
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hk rv lmu2 xmu2 g0x0 wax2 d0x0 d2x2
    ·rcases nu with d1x0|d1x0
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 4 ζ h.q.hc h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur hk rv lmu xmu g0x0 wax2 d1x0 d2x2
     ·obtain ⟨d2x0,d2x1,d2x2⟩:=eqn2
      exact Int.not_lt.mp fun ζ=>FQ.f17 frk9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut ur ie hk rv g0x0 wax0 wax1 wax2 d2x2
  ·have y2:=rest2 (by omega)
   simp only[TSpec62,auxSpec] at y2
   have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu2 with d0x0|d0x0
   ·rcases nu with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk13 0 ζ h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av ur cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk13 1 ζ h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0
   ·rcases nearDiv53 nuq2 with d1x0|⟨d1x0,d1x1⟩
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk13 2 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av cm ie hk lmu xmu g0x0 y2 y d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 5 ζ h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut uv cm ie hk hs lmu2 xmu2 g0x0 y2 y d0x0 d1x0 d2x0
    ·rcases nu with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk13 3 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un av ur cm hk rv lmu xmu g0x0 y2 y d0x0 d2x0
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 g0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 6 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk hk hs rv xmu2 g0x0 y2 y d1x0 d1x1 d2x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 7 ζ h.q.he.1 h.q.hi h.q.hs h.bi h.cz h.pay.pos ut uk hk hs rv xmu2 y2 y d1x0 d1x1 d2x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 8 ζ h.q.hi h.q.hr h.b0 h.so h.cz h.pay.pos ut ur cm ie hk rv xmu y2 y d0x0 d1x0 d2x0 d3x1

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
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x2 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 16 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2 d0x2
   ·obtain ⟨d0x0,d0x1⟩:=compatibleMain67x3 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 17 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 d0x1
   ·obtain ⟨d0x0,d0x1,d0x2,d0x3⟩:=compatibleMain67x4 (extra) wax0 (by decide)
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 18 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av hg la high.eq wax0 wax1 wax2 wax3 d0x3
   ·obtain ⟨d0x0,d0x1,d0x2⟩:=compatibleMain67x5 (extra) wax0 (by decide)
    rcases splitGap53 h.q.hp (by decide) (22) with d1x0|d1x0
    ·rcases step53 r (44) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 3 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 19 ζ h.q.hc h.q.hL h.q.hi h.q.ha h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 wax2 d0x2 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 20 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0
   ·obtain ⟨d0x0,d0x1,d0x2,_⟩:=compatibleMain67x6 (extra) wax0 (by decide)
    rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 21 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (21) with d2x0|d2x0
     ·rcases step53 r (42) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 0 h.q.hv.1 h.q.hv.2 h.q.ha hg lm high.eq d1x1 d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 p (194) with d5x0|d5x0
        ·rcases step53 k (53) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 22 ζ h.q.hc h.q.hX h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d1x3 d2x0 d3x0 d4x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 23 ζ h.q.hc h.q.hX h.q.he.2 h.q.ha h.bi h.cz ut g0x0 wax1 wax2 d0x0 d0x2 d1x0 d1x3 d2x0 d4x0 d5x0 d6x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 24 ζ h.q.hc h.q.hX h.q.ha h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x2 d2x0 d3x0 d4x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f7 frk4 1 h.q.he.2 h.q.hv.2 hg high.eq high.w2 d2x0 d4x0 d4x1
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk12 9 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ay high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d4x0
       ·rcases step53 p (184) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 25 ζ h.q.hc h.q.hX h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3 d2x0 d3x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 26 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d2x0 d3x0 d5x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 27 ζ h.q.hc h.q.hX h.q.hi h.bi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x2 d1x3 d2x0 d3x0 d3x1 d3x5
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases step53 k (53) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f8 frk5 4 h.q.he.2 lm high.eq g0x0 wax0 d1x1 d2x0 d3x0
      ·rcases step53 p (194) with d4x0|d4x0
       ·rcases step53 a (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f9 frk6 0 h.q.he.2 high.eq g0x0 wax0 d1x2 d1x3 d2x0 d3x0 d4x0 d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 28 ζ h.q.hc h.q.hX h.q.he.2 h.q.hi h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x3 d2x0 d3x0 d5x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 29 ζ h.q.hc h.q.hX h.q.hi h.q.ha h.bi h.cz ut hg high.eq wax0 wax1 wax2 d0x2 d1x0 d1x2 d2x0 d3x0 d4x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f6 frk3 1 h.q.he.2 h.q.hi high.w2 d1x2 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 30 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x2 d1x0 d1x1 d1x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk10 31 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 1 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 y7 d0x0 d0x1 d0x3 d1x1
    ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8 d0x1 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.bi h.cz ut high.eq high.w2 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 5 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz ut ie lm high.w2 high.w5 g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
     ·obtain ⟨d1x0,d1x1⟩:=compatibleMain67x7 (extra) wax0 (by decide)
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax1 ge8 d0x0 d0x1 d0x3 d1x1
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 7 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 8 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos h.pay.pole.1 ut av la high.eq high.w2 g0x0 g0x1 y y2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have y2:=restY (by omega)
   simp only[TSpec62,auxSpec] at y2
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk11 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y y2
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
