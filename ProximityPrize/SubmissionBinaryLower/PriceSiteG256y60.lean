import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option Elab.async false

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8044652534 (.sub (.v 0) (.v 1))) (.mul 5578096649 (.v 1))) (.mul (-15689365966) (.v 2))) (.mul 3440637817 (.v 3))) (.mul 4404050526 (.sub (.v 4) (.v 5)))) (.mul (-7844684103) (.v 6))) (.mul (-2137440352) (.sub (.v 7) (.v 5)))) (.mul 1000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 132991214 (.v 11))) (.mul 960 (.v 10))) (.mul 2120 (.v 12))) (.mul 216744797 (.v 13))) (.mul 303386 (.v 14))) (.mul 160701839 (.v 15))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr2:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr5:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr6:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr16:FQ.R:=.le (.k 256) (.v 16)
private noncomputable def fr17:FQ.R:=.le (.neg (.v 16)) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.mul (-2) (.v 16)) (.v 14)
private noncomputable def fr19:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.v 16)
private noncomputable def fr20:FQ.R:=.le (.mul (-4) (.v 16)) (.v 15)
private noncomputable def fr21:FQ.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr22:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr23:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.v 16))
private noncomputable def fr24:FQ.R:=.le (.mul (-8) (.v 16)) (.v 15)
private noncomputable def fr25:FQ.R:=.le (.mul 3 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr26:FQ.R:=.le (.mul (-12) (.v 16)) (.v 15)
private noncomputable def fr27:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr29:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.v 16))
private noncomputable def fr30:FQ.R:=.le (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def fr31:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8044652534 (.sub (.v 0) (.v 1))) (.mul 5578096649 (.v 1))) (.mul (-15689365966) (.v 2))) (.mul 3440637817 (.v 3))) (.mul 4404050526 (.sub (.v 4) (.v 5)))) (.mul (-7844684103) (.v 6))) (.mul (-2137440352) (.sub (.v 7) (.v 5)))) (.mul 1000 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 132991214 (.v 11))) (.mul 4998697468 (.v 6))) (.mul 960 (.v 10))) (.mul (-2303086640) (.v 17))) (.mul 2120 (.v 12))) (.mul 216744797 (.v 13))) (.mul 303386 (.v 14))) (.mul 160701839 (.v 15))) (.k 0)
private noncomputable def fr32:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr34:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr35:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr36:FQ.R:=.le (.v 16) (.v 17)
private noncomputable def fr37:FQ.R:=.le (.add (.mul (-12) (.v 16)) (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr38:FQ.R:=.le (.sub (.mul 2 (.v 17)) (.v 0)) (.v 4)
private noncomputable def fr39:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr40:FQ.R:=.le (.add (.mul 2 (.v 17)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fr41:FQ.R:=.le (.sub (.v 17) (.v 16)) (.v 11)
private noncomputable def fr42:FQ.R:=.le (.add (.v 16) (.v 6)) (.v 4)
private noncomputable def fr43:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr44:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fr45:FQ.R:=.le (.v 17) (.v 4)
private noncomputable def fr46:FQ.R:=.le (.mul 2 (.v 16)) (.v 17)
private noncomputable def fr47:FQ.R:=.lt (.v 3) (.mul (-9) (.v 4))
private noncomputable def fr48:FQ.R:=.eq (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2))) (.mul 2 (.v 4))
private noncomputable def fr49:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 0) (.v 1)) (.v 2)))) (.mul 15 (.v 4))) (.v 3)
private noncomputable def fr50:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr51:FQ.R:=.le (.mul (-9) (.v 16)) (.v 15)
private noncomputable def fr52:FQ.R:=.le (.sub (.mul 3 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.v 16))) (.v 15)
private noncomputable def fr53:FQ.R:=.le (.mul 7 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr54:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr55:FQ.R:=.le (.sub (.v 18) (.v 16)) (.v 13)
private noncomputable def fr56:FQ.R:=.le (.sub (.v 18) (.mul 2 (.v 16))) (.v 14)
private noncomputable def fr57:FQ.R:=.le (.v 18) (.v 16)
private noncomputable def fr58:FQ.R:=.le (.mul (-5) (.v 16)) (.v 15)
private noncomputable def fr59:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 17))) (.v 7)) (.v 4))) (.v 18)
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 4 (.v 17)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 18)
private noncomputable def fr61:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr62:FQ.R:=.le (.v 18) (.mul 2 (.v 16))
private noncomputable def fr63:FQ.R:=.le (.mul 2 (.v 16)) (.v 13)
private noncomputable def fr64:FQ.R:=.le (.mul 2 (.v 16)) (.v 15)
private noncomputable def fr65:FQ.R:=.le (.v 16) (.v 14)
private noncomputable def fr66:FQ.R:=.le (.mul 9 (.v 16)) (.v 15)
private noncomputable def fr67:FQ.R:=.eq (.v 17) (.v 16)
private noncomputable def fr68:FQ.R:=.le (.v 18) (.mul 3 (.v 16))
private noncomputable def fr69:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr70:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fr71:FQ.R:=.le (.mul 4 (.v 16)) (.v 13)
private noncomputable def fr72:FQ.R:=.le (.mul 3 (.v 16)) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr74:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr75:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr76:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr77:FQ.R:=.le (.add (.mul (-3) (.v 16)) (.mul 3 (.v 18))) (.v 15)
private noncomputable def fr78:FQ.R:=.le (.neg (.v 16)) (.v 14)
private noncomputable def fr79:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 17)) (.v 8)) (.v 4))
private noncomputable def fr80:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr81:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fr82:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.v 16))
private noncomputable def fr83:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.v 16))
private noncomputable def fr84:FQ.R:=.le (.mul (-6) (.v 16)) (.v 15)
private noncomputable def fr85:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.v 16))
private noncomputable def fr86:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 115))
private noncomputable def fr87:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr88:FQ.R:=.le (.v 3) (.k 143)
private noncomputable def fr89:FQ.R:=.le (.add (.k 143) (.k 1)) (.v 3)
private noncomputable def fr90:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 116))
private noncomputable def fr91:FQ.R:=.le (.mul 2 (.add (.k 116) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr92:FQ.R:=.le (.v 3) (.k 144)
private noncomputable def fr93:FQ.R:=.le (.add (.k 144) (.k 1)) (.v 3)
private noncomputable def fr94:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 117))
private noncomputable def fr95:FQ.R:=.le (.mul 2 (.add (.k 117) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr96:FQ.R:=.le (.v 3) (.k 145)
private noncomputable def fr97:FQ.R:=.le (.add (.k 145) (.k 1)) (.v 3)
private noncomputable def fr98:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 118))
private noncomputable def fr99:FQ.R:=.le (.mul 2 (.add (.k 118) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr100:FQ.R:=.le (.mul (-3) (.v 16)) (.v 15)
private noncomputable def fr101:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.v 16))
private noncomputable def fr102:FQ.R:=.le (.mul 0 (.v 16)) (.v 15)
private noncomputable def fr103:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.v 16))
private noncomputable def fr104:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr106:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def fr107:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr108:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr109:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 17)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fr110:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.v 16))
private noncomputable def fr111:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr112:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fr113:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fr114:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr115:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def fr116:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr117:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fr118:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr119:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.v 16))
private noncomputable def fr120:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 17)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr121:FQ.R:=.le (.mul 8 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr122:FQ.R:=.eq (.v 17) (.mul 2 (.v 16))
private noncomputable def fr123:FQ.R:=.eq (.v 11) (.v 17)
private noncomputable def fr124:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.v 16))
private noncomputable def fr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.v 16))
private noncomputable def fr126:FQ.R:=.le (.mul 11 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr127:FQ.R:=.eq (.v 17) (.mul 3 (.v 16))
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.v 17)) (.mul 3 (.v 11))
private noncomputable def fr129:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.v 16))
private noncomputable def fr130:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.v 16))
private noncomputable def fr131:FQ.R:=.le (.mul 17 (.v 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr132:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr133:FQ.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fr134:FQ.R:=.le (.mul 4 (.v 16)) (.v 11)
private noncomputable def fr135:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 612222 (.sub (.v 0) (.v 1))) (.mul 321897 (.v 1))) (.mul (-615705) (.v 2))) (.mul 150000 (.v 3))) (.mul 358553 (.sub (.v 4) (.v 5)))) (.mul (-363201) (.v 6))) (.mul (-103513) (.sub (.v 7) (.v 5)))) (.mul 2 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 22446 (.v 11))) (.mul 9255 (.v 16))) (.mul 64581 (.v 10))) (.mul 17 (.v 12))) (.mul 19421 (.v 13))) (.mul 12756 (.v 14))) (.mul 8647 (.v 15))) (.k 0)
private noncomputable def fr136:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr137:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 612222 (.sub (.v 0) (.v 1))) (.mul 321897 (.v 1))) (.mul (-615705) (.v 2))) (.mul 150000 (.v 3))) (.mul 358553 (.sub (.v 4) (.v 5)))) (.mul (-363201) (.v 6))) (.mul (-103513) (.sub (.v 7) (.v 5)))) (.mul 2 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 22446 (.v 11))) (.mul 9255 (.v 17))) (.mul 64581 (.v 10))) (.mul 17 (.v 12))) (.mul 19421 (.v 13))) (.mul 12756 (.v 14))) (.mul 8647 (.v 15))) (.k 0)
private noncomputable def fr138:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 17)
private noncomputable def fr139:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr140:FQ.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr141:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fr142:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 17)
private noncomputable def fr143:FQ.R:=.le (.k 0) (.v 17)
private noncomputable def fr144:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 17) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr145:FQ.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fr146:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fr147:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 17))
private noncomputable def fr148:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr149:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 17))
private noncomputable def fr150:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 17))
private noncomputable def fr151:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 17))
private noncomputable def fr152:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 17))
private noncomputable def fr153:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 612222 (.sub (.v 0) (.v 1))) (.mul 321897 (.v 1))) (.mul (-615705) (.v 2))) (.mul 150000 (.v 3))) (.mul 358553 (.sub (.v 4) (.v 5)))) (.mul (-363201) (.v 6))) (.mul (-103513) (.sub (.v 7) (.v 5)))) (.mul 2 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 22446 (.v 11))) (.mul 7 (.v 6))) (.mul 9255 (.v 18))) (.mul 64581 (.v 10))) (.mul (-193674) (.v 17))) (.mul 17 (.v 12))) (.mul 19421 (.v 13))) (.mul 12756 (.v 14))) (.mul 8647 (.v 15))) (.k 0)
private noncomputable def fr154:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 18)
private noncomputable def fr155:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr156:FQ.R:=.le (.k 0) (.v 18)
private noncomputable def fr157:FQ.R:=.le (.add (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.k 66)) (.mul 3 (.add (.add (.v 18) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr158:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 612222 (.sub (.v 0) (.v 1))) (.mul 321897 (.v 1))) (.mul (-615705) (.v 2))) (.mul 150000 (.v 3))) (.mul 358553 (.sub (.v 4) (.v 5)))) (.mul (-363201) (.v 6))) (.mul (-103513) (.sub (.v 7) (.v 5)))) (.mul 2 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 22446 (.v 11))) (.mul 7 (.v 6))) (.mul 9255 (.v 19))) (.mul 64581 (.v 10))) (.mul (-193674) (.v 17))) (.mul 17 (.v 12))) (.mul 19421 (.v 13))) (.mul 12756 (.v 14))) (.mul 8647 (.v 15))) (.k 0)
private noncomputable def fr159:FQ.R:=.le (.k 0) (.v 19)
private noncomputable def fr160:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 19) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr161:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr162:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr163:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 18)
private noncomputable def fr164:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 18))
private noncomputable def fr165:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr166:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 18))
private noncomputable def fr167:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 18)
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr106,fr107],[1,1]⟩]
private theorem frk0:FQ.allOk 1 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr47,fr48,fr49],[1,(-3),1]⟩]
private theorem frk1:FQ.allOk 5 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,13120,2466555885,2960,2266598574,1120,1000,132991214,2120,2266604814,5578078169,4240,(-3440633577),216744797,303386,160701839]⟩]
private theorem frk2:FQ.allOk 16 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr16,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr17,fr18,fr9,fr10,fr19,fr20,fr21],[4,2117,52480,9866223540,11840,9066394296,4480,12480,531964856,8480,866979188,1213544,9066419256,22312312676,(-3440637817),642807356,8480]⟩,⟨[fr0,fr16,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr17,fr18,fr22,fr9,fr10,fr11,fr23,fr24],[4,869397550,56960,9866223540,11840,9066380856,4000,531964856,8480,866979188,1213544,8960,9066414776,22312312676,25920,(-3440631337),642807356]⟩,⟨[fr0,fr16,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr17,fr18,fr22,fr9,fr10,fr11,fr25,fr26],[4,1738799463,56960,9866223540,11840,9066380856,4000,531964856,8480,866979188,1213544,8960,9066414776,22312312676,25920,3440631337,642807356]⟩,⟨[fr0,fr16,fr1,fr2,fr27,fr3,fr6,fr7,fr8,fr17,fr18,fr22,fr9,fr28,fr11,fr29,fr30],[4,472916095,4533247388,9866223540,17779122248,11840,4000,531964856,8480,866979188,1213544,9066389816,4533224348,22312312676,4533216348,1342322371,642807356]⟩,⟨[fr135,fr3,fr136,fr7,fr8,fr2,fr34,fr74,fr5,fr6,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[10,645850,92550,224460,170,2456584,446666,876499,570318,20,990061,1195132,560188,(-46480),194210,127560,86470]⟩]
private theorem frk3:FQ.allOk 17 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr31,fr16,fr2,fr32,fr33,fr27,fr34,fr3,fr4,fr35,fr6,fr7,fr8,fr17,fr18,fr36,fr37,fr38],[1,502396639,2257537601,2266591694,4951023317,2845986635,209018284,2960,10320088962,12586701136,1000,132991214,2120,216744797,303386,2648170276,160701839,2475628458]⟩,⟨[fr31,fr16,fr32,fr33,fr39,fr27,fr34,fr3,fr4,fr35,fr5,fr6,fr7,fr8,fr17,fr18,fr36,fr37,fr40],[1,66214925,9054093,435948115,2257537601,2627895778,2466555885,2960,3765567016,5814088333,218090857,1000,132991214,2120,216744797,303386,2211988562,160701839,2257537601]⟩,⟨[fr31,fr16,fr1,fr2,fr34,fr3,fr4,fr35,fr6,fr41,fr8,fr17,fr42,fr19,fr26,fr14,fr21,fr38],[12,5979699785,6952739292,7286357944,22312312676,35520,71823794800,99023140888,1169623294,1595894568,25440,2600937564,34151839620,834242887,1928422068,3640632,1169611294,13020572556]⟩,⟨[fr31,fr16,fr1,fr43,fr32,fr27,fr34,fr3,fr4,fr44,fr6,fr7,fr8,fr17,fr36,fr19,fr26,fr14,fr40],[20,415855489,49331272900,4359948348,49511420364,56919732700,53691066048,59200,103202660812,49511634764,20000,2659824280,42400,4334895940,52961536728,9642343939,3214036780,6067720,49511634764]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr4,fr35,fr6,fr41,fr8,fr17,fr18,fr45,fr19,fr26,fr46],[12,18761558205,22312534436,7286357944,34151839620,22312312676,35520,71823794800,99023140888,12000,1595894568,25440,2600937564,3640632,49511634764,834242887,1928422068,23470489652]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr4,fr35,fr6,fr41,fr8,fr18,fr50,fr45,fr42,fr51,fr13],[2,473838239,3440674777,1492473953,1224063070,2606394930,5920,13082956316,17616180664,2000,265982428,4240,606772,834242887,4340190852,3633667313,321403678,433489594]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr4,fr35,fr6,fr41,fr8,fr17,fr18,fr45,fr42,fr25,fr52],[12,5193115187,22312534436,7286357944,10681349968,22312312676,35520,71823794800,99023140888,12000,1595894568,25440,2600937564,3640632,26041145112,23470489652,4951023317,1928422068]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr4,fr35,fr6,fr41,fr8,fr17,fr18,fr50,fr45,fr42,fr20],[2,1647367035,3440674777,1492473953,1224063070,2606394930,5920,13082956316,17616180664,2000,265982428,4240,433489594,606772,834242887,4340190852,3633667313,321403678]⟩,⟨[fr31,fr16,fr1,fr2,fr32,fr34,fr3,fr35,fr6,fr41,fr8,fr17,fr18,fr50,fr45,fr42,fr53,fr26],[4,1212432897,36719451396,4209010976,31062164912,316537580,11840,9066448696,4000,531964856,8480,866979188,1213544,5340674984,8680381704,6043271556,612031535,642807356]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr69,fr44,fr5,fr70,fr41,fr8,fr54,fr61,fr71,fr72,fr66,fr67,fr73],[6,66715542,10321989171,4477421859,17075884650,10321913451,6799809942,6000,35160,6000,797947284,12720,834242887,24755782222,1300468782,1820316,964211034,13020572556,6799792182]⟩,⟨[fr31,fr16,fr2,fr74,fr34,fr35,fr5,fr6,fr41,fr8,fr54,fr61,fr71,fr72,fr66,fr67,fr75,fr76],[6,66715542,4477421859,6753895479,10321913451,3277648713,10322024331,6000,797947284,12720,834242887,7679897572,1300468782,1820316,964211034,13020572556,17760,30874126587]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr36,fr79,fr80,fr81,fr26,fr82,fr13,fr78],[20,14920228904,54671404996,51558006624,7141477308,4446011912,59200,45332243480,20000,2659824280,42400,53494737984,(-49778235392),1333003140,49778255392,3214036780,9908944567,4334895940,6067720]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr17,fr36,fr79,fr80,fr81,fr26,fr83,fr14],[20,682456117,54671404996,51558006624,7141477308,4446011912,59200,45332243480,20000,2659824280,42400,4334895940,53494737984,(-49778235392),1333003140,49778255392,3214036780,9908944567,6067720]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr18,fr36,fr79,fr80,fr81,fr51,fr23,fr13],[20,4738382390,54671404996,51558006624,7141477308,4446011912,59200,45332243480,20000,2659824280,42400,6067720,53494737984,(-49778235392),1333003140,49778255392,3214036780,9908944567,4334895940]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr69,fr44,fr6,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr86],[10,11301162828,29246691956,32089918804,16192530438,4711942532,29600,7555354180,10000,1329912140,21200,2167447970,3033860,41280150234,(-32155508317),24600154137,1607018390,6054453792,12332818225]⟩,⟨[fr31,fr43,fr32,fr27,fr34,fr69,fr44,fr6,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr87,fr88],[4,8308327934,10575734956,1956547044,6405242144,11840,3022141672,4000,531964856,8480,866979188,1213544,8601246114,(-8906796337),5884654665,642807356,1291665234,3542744831,5650581414]⟩,⟨[fr31,fr43,fr32,fr27,fr3,fr4,fr35,fr70,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr89,fr90],[2,5242349744,4261617960,1158748922,5920,2232966596,6766190944,2000,265982428,4240,433489594,606772,5569284234,(-5087728757),5087730757,321403678,1068719676,980692824,554506409]⟩,⟨[fr31,fr43,fr32,fr27,fr34,fr69,fr44,fr6,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr91,fr92],[4,8308327934,10575734956,1956547044,6405242144,11840,3022141672,4000,531964856,8480,866979188,1213544,8601246114,(-8906796337),5884654665,642807356,1291665234,3542744831,5650581414]⟩,⟨[fr31,fr1,fr43,fr32,fr27,fr3,fr35,fr70,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr93,fr94],[2,2232966596,5242349744,6494584556,1158748922,5920,4533224348,2000,265982428,4240,433489594,606772,5569284234,(-5087728757),5087730757,321403678,1068719676,980692824,554506409]⟩,⟨[fr31,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr95,fr96],[16,43055281250,40791843468,4804058184,4465933192,47360,36265794784,16000,2127859424,33920,3467916752,4854176,41204823978,(-39027105109),39027121109,2571229424,7433274110,1704606867,2202807090]⟩,⟨[fr31,fr43,fr32,fr27,fr3,fr4,fr35,fr70,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr97,fr98],[2,5242349744,4261617960,1158748922,5920,2232966596,6766190944,2000,265982428,4240,433489594,606772,5569284234,(-5087728757),5087730757,321403678,1068719676,980692824,554506409]⟩,⟨[fr31,fr43,fr32,fr27,fr34,fr3,fr4,fr35,fr70,fr7,fr8,fr17,fr18,fr36,fr79,fr81,fr84,fr85,fr99],[6,16053946840,14746239528,2168656334,1307590432,17760,1468538060,15068211104,6000,797947284,12720,1300468782,1820316,15727159878,(-14772839859),14772845859,964211034,2879261420,134417617]⟩,⟨[fr31,fr16,fr1,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr36,fr79,fr81,fr100,fr101,fr13,fr78],[20,4743982912,3999009420,53871603112,53690811648,7408077936,4179411284,59200,45332243480,20000,2659824280,42400,52961536728,(-49511634764),49511654764,3214036780,9642343939,4334895940,6067720]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr3,fr35,fr6,fr7,fr8,fr17,fr36,fr79,fr81,fr102,fr103,fr14,fr76],[20,414921093,53871583112,49691782228,7408097936,4179431284,59200,45332243480,20000,2659824280,42400,4334895940,52961536728,(-49511634764),49511634764,3214036780,9642343939,6067720,3999029420]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr17,fr36,fr79,fr81,fr102,fr103,fr14,fr104],[2,181457439,5547120688,5209120788,820787982,337960940,5920,4533224348,2000,265982428,4240,433489594,5536094238,(-5071133759),5071135759,321403678,984229441,606772,199950471]⟩,⟨[fr31,fr1,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr7,fr8,fr17,fr36,fr79,fr81,fr102,fr103,fr14,fr105],[14,3629148780,37378185304,37915505028,5019686118,3091556336,41440,31732570436,14000,1861876996,29680,3034427158,36575170398,(-34409191679),34409205679,2249825746,6708148648,4247404,414921093]⟩,⟨[fr31,fr16,fr2,fr32,fr27,fr44,fr6,fr41,fr8,fr18,fr79,fr108,fr109,fr67,fr20,fr110,fr13,fr75,fr76],[12,81727530,29598670620,9066226936,11839518944,9066448696,12000,1595894568,25440,3640632,57870513332,9066424696,22312320676,52532889072,1928422068,(-10321913451),2600937564,35520,133874017176]⟩,⟨[fr31,fr16,fr2,fr69,fr44,fr70,fr41,fr8,fr18,fr111,fr79,fr108,fr67,fr20,fr110,fr13,fr112,fr113,fr76],[4,27242510,9866223540,11840,3022141672,4000,531964856,8480,1213544,2084371008,4415290660,10459593684,17510963024,642807356,(-3440637817),866979188,468846372,6968581960,8843994488]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr69,fr70,fr41,fr8,fr18,fr79,fr108,fr67,fr20,fr110,fr13,fr114,fr115,fr116],[4,27242510,4415364580,9866223540,11383946540,11840,4000,531964856,8480,1213544,4415290660,17897022016,17510963024,642807356,(-3440637817),866979188,(-8830624200),4415286660,9066425016]⟩,⟨[fr31,fr16,fr2,fr27,fr69,fr44,fr6,fr41,fr8,fr18,fr79,fr108,fr109,fr67,fr20,fr110,fr13,fr73,fr76],[4,27242510,9866223540,6968581960,4533113468,73920,4000,531964856,8480,1213544,13246019820,9066292856,4415364580,17510963024,642807356,(-3440637817),866979188,4533101628,26492218520]⟩,⟨[fr31,fr16,fr1,fr2,fr69,fr70,fr41,fr8,fr18,fr111,fr79,fr109,fr67,fr20,fr110,fr13,fr73,fr117,fr118],[4,27242510,5929724628,9866223540,4533224348,4000,531964856,8480,1213544,49859157276,31378761372,13481735356,17510963024,642807356,(-3440637817),866979188,4533212508,9066448696,12898306588]⟩,⟨[fr31,fr16,fr2,fr32,fr27,fr44,fr6,fr41,fr8,fr17,fr18,fr79,fr108,fr109,fr67,fr24,fr119,fr75,fr76],[12,89015145,29598670620,9066226936,11839518944,9066448696,12000,1595894568,25440,2600937564,3640632,57870513332,9066424696,22312320676,52532889072,1928422068,(-10321913451),35520,133874017176]⟩]
private theorem frk4:FQ.allOk 18 frc4=true:=by decide +kernel
@[reducible] private noncomputable def frc5:List FQ.C:=[⟨[fr31,fr16,fr2,fr69,fr44,fr70,fr41,fr8,fr17,fr18,fr111,fr79,fr108,fr120,fr67,fr24,fr119,fr113,fr76],[4,29671715,9866223540,11840,3022141672,4000,531964856,8480,866979188,1213544,3022063752,3946444288,10225170498,234423186,17510963024,642807356,(-3440637817),6968581960,8843994488]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr69,fr70,fr41,fr8,fr17,fr18,fr79,fr108,fr67,fr24,fr119,fr114,fr115,fr116],[4,29671715,4415364580,9866223540,11383946540,11840,4000,531964856,8480,866979188,1213544,4415290660,17897022016,17510963024,642807356,(-3440637817),(-8830624200),4415286660,9066425016]⟩,⟨[fr31,fr16,fr2,fr27,fr69,fr44,fr6,fr41,fr8,fr17,fr18,fr79,fr108,fr109,fr67,fr24,fr119,fr73,fr76],[4,29671715,9866223540,6968581960,4533113468,73920,4000,531964856,8480,866979188,1213544,13246019820,9066292856,4415364580,17510963024,642807356,(-3440637817),4533101628,26492218520]⟩,⟨[fr31,fr16,fr1,fr2,fr69,fr70,fr41,fr8,fr17,fr18,fr111,fr79,fr109,fr67,fr24,fr119,fr73,fr117,fr118],[4,29671715,5929724628,9866223540,4533224348,4000,531964856,8480,866979188,1213544,49859157276,31378761372,13481735356,17510963024,642807356,(-3440637817),4533212508,9066448696,12898306588]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr3,fr4,fr35,fr70,fr41,fr8,fr17,fr18,fr79,fr108,fr120,fr67,fr26,fr121],[4,899080108,77920,9866223540,6968659880,11840,8594647064,17661095760,4000,531964856,8480,866979188,1213544,4000,11274092026,2207643330,17510963024,642807356,3440637817]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr4,fr35,fr70,fr8,fr17,fr18,fr79,fr81,fr122,fr123,fr100,fr75,fr124],[20,10472484845,53871603112,49691802228,7408077936,4179411284,3999009420,49331252900,20000,42400,4334895940,6067720,(-49511634764),49511654764,(-55621361008),(-2659824280),3214036780,59200,9642343939]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr4,fr35,fr70,fr8,fr18,fr79,fr81,fr122,fr123,fr100,fr75,fr125,fr13],[20,5165036846,53871603112,49691802228,7408077936,4179411284,3999009420,49331252900,20000,42400,6067720,(-49511634764),49511654764,(-55621361008),(-2659824280),3214036780,59200,9642343939,4334895940]⟩,⟨[fr31,fr16,fr2,fr32,fr27,fr44,fr6,fr8,fr17,fr18,fr79,fr108,fr109,fr122,fr123,fr100,fr75,fr126,fr76],[12,81784785,29598670620,9066226936,11839518944,9066448696,12000,25440,2600937564,3640632,57870513332,9066424696,22312320676,52532889072,(-1595894568),1928422068,35520,10321913451,133874017176]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr3,fr4,fr35,fr70,fr8,fr17,fr18,fr79,fr81,fr122,fr123,fr100,fr124],[20,10472484845,53871603112,49691802228,7408077936,4179411284,59200,3999009420,49331252900,20000,42400,4334895940,6067720,(-49511634764),49511654764,(-55621361008),(-2659824280),3214036780,9642343939]⟩,⟨[fr31,fr16,fr1,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr8,fr18,fr79,fr81,fr122,fr123,fr100,fr125,fr13],[20,5165036846,3999009420,53871603112,53690811648,7408077936,4179411284,59200,45332243480,20000,42400,6067720,(-49511634764),49511654764,(-55621361008),(-2659824280),3214036780,9642343939,4334895940]⟩,⟨[fr31,fr16,fr2,fr69,fr44,fr70,fr8,fr17,fr18,fr111,fr79,fr108,fr122,fr123,fr100,fr112,fr113,fr126,fr76],[4,27261595,9866223540,11840,3022141672,4000,8480,866979188,1213544,2084371008,4415290660,10459593684,17510963024,(-531964856),642807356,468846372,6968581960,3440637817,8843994488]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr69,fr70,fr8,fr17,fr18,fr79,fr108,fr122,fr123,fr100,fr126,fr114,fr115,fr116],[4,27261595,4415364580,9866223540,11383946540,11840,4000,8480,866979188,1213544,4415290660,17897022016,17510963024,(-531964856),642807356,3440637817,(-8830624200),4415286660,9066425016]⟩,⟨[fr31,fr16,fr2,fr27,fr69,fr44,fr6,fr8,fr17,fr18,fr79,fr108,fr109,fr122,fr123,fr100,fr73,fr126,fr76],[4,27261595,9866223540,6968581960,4533113468,73920,4000,8480,866979188,1213544,13246019820,9066292856,4415364580,17510963024,(-531964856),642807356,4533101628,3440637817,26492218520]⟩,⟨[fr31,fr16,fr43,fr32,fr34,fr3,fr35,fr6,fr8,fr17,fr18,fr79,fr109,fr81,fr122,fr123,fr100,fr118,fr124],[96,47711125869,253981356441,258476492722,18527189331,284160,217594768704,96000,203520,20807500512,29125056,(-228451361874),2556801387,236121766035,(-258800768400),(-12767156544),15427376544,11512049846,44749170075]⟩,⟨[fr31,fr16,fr43,fr32,fr34,fr3,fr35,fr6,fr8,fr18,fr79,fr109,fr81,fr122,fr123,fr100,fr118,fr125,fr13],[96,23769456306,253981356441,258476492722,18527189331,284160,217594768704,96000,203520,29125056,(-228451361874),2556801387,236121766035,(-258800768400),(-12767156544),15427376544,11512049846,44749170075,20807500512]⟩,⟨[fr31,fr16,fr1,fr2,fr69,fr70,fr8,fr17,fr18,fr111,fr79,fr109,fr122,fr123,fr100,fr73,fr117,fr118,fr126],[4,27261595,5929724628,9866223540,4533224348,4000,8480,866979188,1213544,49859157276,31378761372,13481735356,17510963024,(-531964856),642807356,4533212508,9066448696,12898306588,3440637817]⟩,⟨[fr31,fr16,fr43,fr32,fr27,fr34,fr4,fr35,fr70,fr8,fr17,fr18,fr79,fr81,fr127,fr128,fr100,fr75,fr129],[60,16739873817,161614809336,149075406684,22224233808,12538233852,11997028260,147993758700,60000,127200,13004687820,18203160,(-148534904292),148534964292,(-164204258744),2659824280,9642110340,177600,28927031817]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr35,fr44,fr70,fr41,fr8,fr79,fr108,fr127,fr100,fr75,fr130,fr13,fr78],[16,222862128,10979546766,19419159498,45535786160,20045734662,9066296056,9066499576,16000,2127859424,33920,(-9066483576),38178530294,16588559664,2571229424,47360,(-3739683937),3467916752,4854176]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr35,fr70,fr41,fr8,fr17,fr18,fr79,fr108,fr109,fr127,fr100,fr75,fr131],[12,4617253029,6534691404,23064212976,29618589832,6534457644,27199346088,12000,1595894568,25440,2600937564,3640632,13599761364,33733803732,4533249788,35107668688,1928422068,35520,7054684629]⟩,⟨[fr31,fr16,fr1,fr43,fr32,fr27,fr34,fr3,fr35,fr70,fr8,fr17,fr18,fr79,fr81,fr127,fr128,fr100,fr129],[60,16739873817,11997028260,161614809336,161072434944,22224233808,12538233852,177600,135996730440,60000,127200,13004687820,18203160,(-148534904292),148534964292,(-164204258744),2659824280,9642110340,28927031817]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr69,fr70,fr41,fr8,fr79,fr108,fr81,fr127,fr100,fr73,fr130,fr13,fr78],[8,111431064,6623073110,13109428050,22767842200,6622917270,9066448696,8000,1063929712,16960,(-42880),24755763782,50880,17360677648,1285614712,9066425016,(-3569791559),1733958376,2427088]⟩,⟨[fr31,fr16,fr1,fr32,fr27,fr3,fr35,fr70,fr41,fr8,fr17,fr18,fr79,fr108,fr81,fr127,fr100,fr113,fr131],[2,80802366,1785358977,1785320017,454501315,5920,4533224348,2000,265982428,4240,433489594,606772,(-1081095850),3452126498,2466555885,2177999152,321403678,1385458035,487040966]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr69,fr70,fr41,fr8,fr79,fr108,fr81,fr100,fr73,fr132,fr130,fr13,fr78],[6,83573298,7679910715,2779295743,23586135768,7679793835,6799836522,6000,797947284,12720,(-6510286278),14769174601,2170122866,964211034,6799818762,4340169412,(-235998375),1300468782,1820316]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr35,fr70,fr41,fr8,fr17,fr18,fr79,fr108,fr109,fr127,fr100,fr131],[12,4617253029,6534691404,23064212976,29618589832,6534457644,35520,27199346088,12000,1595894568,25440,2600937564,3640632,13599761364,33733803732,4533249788,35107668688,1928422068,7054684629]⟩,⟨[fr31,fr16,fr43,fr32,fr34,fr3,fr35,fr6,fr8,fr17,fr18,fr79,fr109,fr81,fr127,fr128,fr100,fr118,fr129],[96,25249717275,253981356441,258476492722,18527189331,284160,217594768704,96000,203520,20807500512,29125056,(-228451361874),2556801387,236121766035,(-254545049552),4255718848,15427376544,11512049846,44749170075]⟩,⟨[fr31,fr16,fr32,fr34,fr69,fr35,fr44,fr6,fr8,fr79,fr108,fr109,fr81,fr128,fr100,fr118,fr130,fr13,fr78],[24,334293192,20130104084,20399939652,71040,26100490512,9432686528,24000,50880,(-22056555260),36534509978,2258277354,19398700794,1063929712,3856844136,15548900364,(-744506679),5201875128,7281264]⟩,⟨[fr31,fr16,fr2,fr32,fr34,fr3,fr35,fr70,fr41,fr8,fr17,fr18,fr79,fr108,fr109,fr127,fr100,fr118,fr131],[100,50019057789,215285673228,112656837192,31369915272,296000,226661217400,100000,13299121400,212000,21674479700,30338600,205666938412,258031132672,68555612804,354120968208,16070183900,72014350232,70330987789]⟩,⟨[fr31,fr16,fr1,fr43,fr27,fr34,fr3,fr35,fr70,fr8,fr17,fr18,fr79,fr80,fr108,fr81,fr133,fr134,fr100],[2,52798764,145090995,859087590,3340411727,1089076274,5920,4533224348,2000,4240,433489594,606772,(-2351559543),84936649,3270739079,2351561543,96945806,265982428,321403678]⟩,⟨[fr137,fr7,fr17,fr18,fr32,fr8,fr138,fr139,fr2,fr140,fr74,fr70,fr16,fr22,fr9,fr141,fr19,fr20,fr142],[18,404028,349578,229608,9064878,306,102005,4298886,5225850,4406231,1768461,36,93482,2371756,1972471,4831197,(-1524860),155646,64585]⟩,⟨[fr137,fr3,fr143,fr7,fr17,fr18,fr32,fr8,fr2,fr140,fr74,fr6,fr144,fr16,fr22,fr9,fr19,fr20,fr145],[908,17454860,3255000,20380968,17634268,11582448,105705040,15436,263615100,333160604,2518464,1816,1716180,62296883,201180988,126087056,(-134501951),7851476,333160604]⟩,⟨[fr137,fr7,fr17,fr18,fr32,fr8,fr2,fr140,fr69,fr70,fr16,fr22,fr10,fr141,fr19,fr20,fr73,fr146,fr147],[6,134676,116526,76536,1217855,102,1741950,1795144,765132,12,25524,1049087,991294,678178,(-502650),51882,377622,419664,27765]⟩,⟨[fr137,fr7,fr17,fr18,fr32,fr8,fr148,fr2,fr140,fr69,fr70,fr16,fr22,fr9,fr10,fr19,fr20,fr146,fr149],[4,89784,77684,51024,215644,68,764089,1161300,563970,258340,8,17016,473332,251748,635174,(-335100),34588,4339,18510]⟩]
private theorem frk5:FQ.allOk 18 frc5=true:=by decide +kernel
@[reducible] private noncomputable def frc6:List FQ.C:=[⟨[fr137,fr7,fr17,fr18,fr32,fr8,fr2,fr140,fr69,fr70,fr16,fr22,fr10,fr141,fr19,fr20,fr73,fr146,fr150],[6,134676,116526,76536,662555,102,1741950,1239844,765132,12,25524,1049087,991294,122878,(-502650),51882,377622,974964,27765]⟩,⟨[fr137,fr3,fr7,fr17,fr18,fr32,fr8,fr1,fr2,fr140,fr4,fr70,fr144,fr16,fr22,fr9,fr19,fr20,fr151],[300,18216924,6733800,5826300,3826800,35030415,5100,18666412,87097500,105266520,17507472,600,48274,1034830,55081125,47299980,(-24891130),2594100,1315839]⟩,⟨[fr137,fr3,fr7,fr17,fr18,fr32,fr8,fr148,fr2,fr140,fr69,fr70,fr16,fr22,fr9,fr10,fr19,fr20,fr152],[2,88211,44892,38842,25512,200372,34,110903,580650,647846,40959,4,8508,329216,214085,136826,(-167550),17294,9255]⟩,⟨[fr137,fr7,fr17,fr18,fr32,fr8,fr138,fr139,fr2,fr140,fr69,fr70,fr144,fr16,fr22,fr9,fr141,fr23,fr24],[84,1885464,1631364,1071504,39994942,1428,256629,29022595,24387300,17138433,1258812,168,173597,1213300,19757637,10494618,17395230,(-5399228),726348]⟩,⟨[fr137,fr143,fr7,fr17,fr18,fr32,fr8,fr2,fr140,fr74,fr69,fr70,fr144,fr16,fr22,fr9,fr141,fr25,fr26],[610,3056787,13692060,11846810,7781160,129270620,10370,177098250,103207875,39522380,18686746,1220,862921,3807460,117751030,64279200,103209095,31504210,5274670]⟩,⟨[fr137,fr143,fr7,fr17,fr18,fr8,fr138,fr27,fr2,fr34,fr69,fr44,fr6,fr16,fr22,fr9,fr11,fr29,fr30],[327,2857817,7339842,6350667,4171212,5559,168568,50987495,66629086,28307189,21119295,168568,654,1054023,47283117,20327547,90703450,15747114,2827569]⟩]
private theorem frk6:FQ.allOk 18 frc6=true:=by decide +kernel
@[reducible] private noncomputable def frc7:List FQ.C:=[⟨[fr31,fr16,fr1,fr2,fr32,fr39,fr27,fr34,fr3,fr35,fr6,fr7,fr8,fr36,fr54,fr55,fr56,fr57,fr58,fr59],[20,24507376417,38585924654,14924739530,53690811648,49511634764,56919732700,34406378170,59200,45332243480,20000,2659824280,42400,52961536728,19284687878,4334895940,6067720,8036945031,3214036780,12377908691]⟩,⟨[fr31,fr16,fr2,fr32,fr27,fr34,fr3,fr4,fr35,fr6,fr7,fr8,fr36,fr54,fr55,fr56,fr57,fr58,fr60],[6,18492330747,4477421859,14433793051,17075919810,10321913451,17760,21478104349,35077777393,6000,797947284,12720,35693114924,834242887,1300468782,1820316,11075619593,964211034,12377908691]⟩,⟨[fr31,fr16,fr1,fr2,fr39,fr27,fr34,fr3,fr35,fr6,fr7,fr41,fr8,fr54,fr61,fr56,fr62,fr63,fr64,fr59],[4,607095210,2348103766,2984947906,4533245788,11383946540,6881275634,11840,9066448696,4000,386109872,145854984,8480,2067243854,8948468608,1213544,1132097903,866979188,642807356,1133311447]⟩,⟨[fr31,fr16,fr1,fr2,fr32,fr27,fr34,fr3,fr35,fr6,fr7,fr8,fr36,fr54,fr56,fr62,fr63,fr64,fr60],[6,15466657174,21478104349,4477421859,35911897400,17075919810,10321913451,17760,13599673044,6000,797947284,12720,35693114924,834242887,1820316,12376088375,1300468782,964211034,12377908691]⟩,⟨[fr31,fr16,fr1,fr2,fr39,fr27,fr34,fr3,fr35,fr5,fr6,fr41,fr8,fr54,fr61,fr55,fr65,fr66,fr67,fr59],[6,3964481256,4054820167,4477421859,5201875128,16010590774,10321913451,17760,12534344008,1065329036,6000,797947284,12720,2568201263,15020696466,1300468782,1820316,964211034,2616822300,1300468782]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr35,fr6,fr41,fr8,fr54,fr61,fr55,fr56,fr68,fr66,fr67,fr60],[6,862071687,3522155649,4477421859,17075919810,10321913451,17760,13599673044,6000,797947284,12720,834242887,17955948700,1300468782,1820316,2097645243,964211034,(-579164808),3399934341]⟩,⟨[fr31,fr16,fr2,fr32,fr39,fr27,fr34,fr3,fr4,fr35,fr6,fr7,fr8,fr17,fr18,fr36,fr54,fr61,fr77,fr59],[6,5125802460,4477421859,1248508077,11570532408,17075919810,10321913451,17760,8292819375,21892492419,6000,797947284,12720,1300468782,1820316,9322544976,4691087023,5471596702,964211034,2892633102]⟩,⟨[fr31,fr16,fr1,fr2,fr27,fr34,fr3,fr4,fr35,fr6,fr41,fr8,fr54,fr61,fr78,fr55,fr46,fr77,fr60],[6,2510800476,1935820563,4477421859,17075919810,10321913451,17760,3172670172,16772343216,6000,797947284,12720,834242887,16369613614,1820316,1300468782,3751834980,964211034,4193101884]⟩,⟨[fr153,fr3,fr154,fr27,fr17,fr18,fr8,fr7,fr32,fr33,fr2,fr34,fr35,fr44,fr155,fr6,fr16,fr42,fr37,fr38],[1,64585,9255,195987,19421,12756,17,22446,389649,96712,253556,36769,69725,9255,157554,2,9255,157952,8647,96837]⟩,⟨[fr153,fr36,fr3,fr156,fr27,fr39,fr17,fr18,fr8,fr7,fr33,fr2,fr34,fr44,fr6,fr16,fr42,fr157,fr37,fr40],[60,3449902,3371964,492408,14878031,2350435,1165260,765360,1020,1346760,185618,9480109,7939391,5184736,120,1441691,6913609,20964,518820,7535171]⟩,⟨[fr153,fr154,fr156,fr27,fr17,fr8,fr32,fr2,fr34,fr69,fr35,fr44,fr70,fr41,fr16,fr50,fr45,fr42,fr26,fr14],[53,333219,157296,8987838,1029313,901,5396189,10079349,3796687,3423005,5671347,333325,106,1189638,698593,1511189,9075084,8417036,458291,676068]⟩,⟨[fr153,fr154,fr156,fr27,fr17,fr18,fr8,fr32,fr2,fr34,fr69,fr35,fr44,fr70,fr41,fr16,fr45,fr19,fr26,fr46],[318,1828236,1114854,113667456,6175878,4056408,5406,22682714,58138028,34185322,20538030,34541316,1828872,636,7137828,51114525,107975098,1511189,2749746,53524594]⟩,⟨[fr153,fr154,fr156,fr27,fr18,fr8,fr32,fr2,fr34,fr69,fr35,fr44,fr70,fr41,fr16,fr45,fr42,fr52,fr13,fr51],[954,5484708,3344562,180428586,12169224,16218,68048142,174414084,102555966,61614090,103623948,5486616,1908,21413484,31511574,163351512,160573782,1511189,18527634,6738049]⟩,⟨[fr153,fr154,fr156,fr27,fr17,fr18,fr8,fr32,fr2,fr34,fr69,fr35,fr44,fr70,fr41,fr16,fr45,fr42,fr52,fr25],[318,1828236,1114854,60142862,6175878,4056408,5406,22682714,58138028,34185322,20538030,34541316,1828872,636,7137828,11066029,54450504,53524594,2749746,6738049]⟩,⟨[fr153,fr154,fr156,fr27,fr17,fr18,fr8,fr32,fr2,fr34,fr69,fr35,fr44,fr70,fr41,fr16,fr50,fr45,fr42,fr20],[53,333219,157296,8987838,1029313,676068,901,5396189,10079349,3796687,3423005,5671347,333325,106,1189638,3012785,1511189,9075084,8417036,458291]⟩,⟨[fr153,fr154,fr156,fr27,fr17,fr18,fr8,fr32,fr2,fr69,fr35,fr44,fr70,fr41,fr16,fr50,fr45,fr42,fr53,fr26],[400,2944674,757326,52216178,7768400,5102400,6800,65082060,81944678,25834000,41513178,2945474,800,8978400,14051035,34185322,68491200,55931426,3796687,3458800]⟩,⟨[fr153,fr54,fr3,fr156,fr27,fr34,fr8,fr2,fr74,fr69,fr5,fr6,fr41,fr16,fr67,fr71,fr72,fr66,fr76],[3,28513,26265,27765,70949,225000,51,645975,588481,167490,430152,6,67338,303,513684,58263,38268,25941,833063]⟩,⟨[fr153,fr54,fr156,fr27,fr34,fr8,fr1,fr2,fr69,fr44,fr70,fr41,fr16,fr61,fr67,fr71,fr72,fr66,fr115,fr161],[6,57026,55530,2179164,450000,102,860304,1291950,387510,251748,12,134676,606,707189,1027368,116526,76536,51882,251736,1330077]⟩,⟨[fr153,fr162,fr156,fr27,fr34,fr8,fr2,fr74,fr69,fr44,fr5,fr70,fr41,fr16,fr67,fr71,fr72,fr66,fr76,fr163],[153,2908326,1334954,3213094,14550383,2601,29869342,31800808,8422407,405611,20149475,306,3434238,15453,26197884,2971413,1951668,1322991,35595722,81061]⟩,⟨[fr153,fr156,fr27,fr154,fr8,fr7,fr2,fr74,fr69,fr44,fr70,fr16,fr36,fr109,fr81,fr82,fr13,fr78,fr26,fr79],[504,4347384,94511524,317136,8568,11312784,1739556,13322118,32550840,21146832,1008,24690092,83416172,2606876,72292122,16611789,9788184,6429024,4358088,(-85300182)]⟩,⟨[fr153,fr156,fr27,fr17,fr8,fr7,fr2,fr74,fr69,fr44,fr70,fr16,fr36,fr109,fr81,fr157,fr83,fr14,fr26,fr79],[5640,50295384,1111491740,109534440,95880,126595440,25809180,95922810,349036872,249328560,11280,67734985,947561620,35187700,805811910,634272,185063235,71943840,48769080,(-949566090)]⟩,⟨[fr153,fr156,fr18,fr27,fr8,fr39,fr7,fr2,fr69,fr44,fr6,fr16,fr36,fr109,fr81,fr157,fr23,fr13,fr51,fr79],[1500,13580523,19134000,317492605,25500,15984135,33669000,6183840,94461684,64950180,3000,20227010,275368160,12646565,214651830,100659,50069325,29131500,12970500,(-257646450)]⟩,⟨[fr153,fr156,fr18,fr27,fr154,fr17,fr8,fr39,fr43,fr7,fr139,fr69,fr44,fr6,fr16,fr36,fr81,fr85,fr84,fr79],[235,2162079,2997660,49469258,12846,4563935,3995,2159981,3510597,5274810,8643399,15177475,9860130,470,198434,50238112,35868486,9096051,2032045,(-47875751)]⟩,⟨[fr153,fr156,fr3,fr27,fr154,fr8,fr7,fr2,fr69,fr44,fr6,fr16,fr36,fr109,fr81,fr101,fr13,fr78,fr100,fr79],[286,2572697,6660075,60574512,74233,4862,6419556,3207154,11811235,16440038,572,3143686,50542960,3311841,39912898,9082983,5554406,3648216,2473042,(-46343180)]⟩,⟨[fr153,fr156,fr27,fr17,fr8,fr39,fr43,fr1,fr7,fr139,fr69,fr44,fr6,fr16,fr36,fr81,fr103,fr14,fr102,fr79],[5,46275,1053904,97105,85,46777,72507,12846,112230,179529,322925,209790,10,4126,1068896,762066,193533,63780,43235,(-1018633)]⟩,⟨[fr153,fr156,fr18,fr8,fr39,fr32,fr2,fr44,fr6,fr41,fr16,fr109,fr67,fr110,fr13,fr20,fr163,fr73,fr108,fr120],[11310,16064586,144270360,192270,1084410890,5850659370,3283575750,666151000,22620,253864260,276809400,435838190,6650913180,(-1310219640),219651510,97797570,88609464,864514002,111703295,1614419315]⟩,⟨[fr153,fr18,fr27,fr154,fr8,fr39,fr32,fr2,fr44,fr6,fr41,fr16,fr109,fr67,fr110,fr13,fr20,fr163,fr79,fr108],[378,4821768,54483963,2142105,6426,7789017,174118544,109742850,27614594,756,8484588,1406272,73879839,159523700,(-32022060),7341138,3268566,1356285,195159436,7750838]⟩,⟨[fr153,fr18,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr67,fr110,fr13,fr20,fr112,fr113,fr164,fr79,fr108],[12,153072,204,2298657,3923197,3483900,775020,503496,24,269352,37128,5004120,(-1005300),233052,103764,1028254,2693291,55530,1474692,67119]⟩,⟨[fr153,fr18,fr27,fr8,fr2,fr69,fr70,fr41,fr16,fr109,fr67,fr110,fr13,fr20,fr73,fr165,fr166,fr76,fr79,fr108],[2,25512,1552642,34,580650,255044,4,44892,6188,338328,834020,(-167550),38842,17294,125874,264794,9255,1121752,922438,139888]⟩,⟨[fr153,fr18,fr27,fr8,fr32,fr2,fr69,fr44,fr70,fr41,fr16,fr67,fr110,fr13,fr20,fr166,fr114,fr115,fr108,fr120],[2,25512,850806,34,437042,580650,129170,83916,4,44892,6188,834020,(-167550),38842,17294,9255,(-895932),176462,447871,122891]⟩,⟨[fr153,fr18,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr109,fr67,fr110,fr13,fr20,fr167,fr164,fr108,fr120],[6640,84699840,112880,569379840,3397399120,1927758000,428844400,278601120,13280,149041440,86475220,180238320,3296394880,(-655162590),128955440,57416080,19779318,20836941,103070240,720098560]⟩,⟨[fr153,fr18,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr109,fr67,fr110,fr13,fr20,fr167,fr166,fr108,fr120],[8320,106129920,141440,567832260,4533134260,2415504000,537347200,349090560,16640,186750720,143501140,316217880,4411595680,(-873646590),161582720,71943040,35327718,20836941,164294900,1062962560]⟩]
private theorem frk7:FQ.allOk 19 frc7=true:=by decide +kernel
@[reducible] private noncomputable def frc8:List FQ.C:=[⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr32,fr2,fr44,fr6,fr41,fr16,fr109,fr67,fr53,fr24,fr163,fr108,fr120],[918,5202255,11710008,144085667,17828478,15606,34894073,220342500,266518350,67064014,1836,20605428,14261980,28496304,331923980,67363350,7937946,3293835,69452669,72180473]⟩,⟨[fr153,fr18,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr109,fr81,fr67,fr53,fr24,fr113,fr164,fr120],[140,1785840,2718940,2380,17383694,60329254,38766168,9041900,5874120,280,3142440,3817345,494106,939666,55875624,11258667,1210580,16236662,647850,8470032]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr109,fr67,fr53,fr24,fr166,fr108,fr120],[124,312126,1581744,41288870,2408204,2108,26800960,36000300,8008540,5202792,248,2783304,1473590,3126754,43385880,8827470,1072228,417747,13174652,8665156]⟩,⟨[fr153,fr156,fr18,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr109,fr67,fr53,fr24,fr167,fr108,fr120],[7778,41673882,99216168,151056538,132226,633322950,2731456130,2258147850,502342130,326349324,15556,174584988,160898630,269371578,2940507140,594790080,67256366,30311508,432787009,671545517]⟩,⟨[fr153,fr18,fr27,fr154,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr41,fr16,fr109,fr67,fr26,fr121,fr108,fr120],[34,433704,6019296,314670,660314,578,3241794,15559450,9871050,2195890,1426572,68,763164,272238,1451232,9143620,293998,1904340,986987,2281699]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr122,fr123,fr100,fr163,fr124,fr79],[1226,11044653,15638856,253817661,23810146,20842,13172407,5540106,73745624,54057642,2452,50494916,14749126,175199172,(-242414892),(-27518796),10601222,301977,38604816,(-196671958)]⟩,⟨[fr153,fr156,fr18,fr27,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr122,fr123,fr100,fr163,fr13,fr120],[3860,28246509,49238160,665465587,65620,19550951,393632618,242542860,114697862,226765402,7720,31370220,215994406,439055820,(-114989400),(-86641560),33377420,7477791,74965060,22012036]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr32,fr2,fr44,fr6,fr16,fr109,fr122,fr123,fr100,fr163,fr126,fr108,fr120],[918,5202255,11710008,144085667,17828478,15606,34894073,220342500,266518350,67064014,1836,12086558,28496304,331923980,(-20605428),7937946,3293835,67363350,69452669,72180473]⟩,⟨[fr153,fr156,fr3,fr18,fr27,fr17,fr8,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr122,fr123,fr100,fr164,fr124,fr79],[1272,11326962,26369316,16225632,269264006,24703512,21624,13180080,55782804,70950120,2544,50802932,14662102,178056660,(-246433360),(-28551312),10998984,222699,39101340,(-202793484)]⟩,⟨[fr153,fr156,fr3,fr18,fr27,fr8,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr122,fr123,fr100,fr164,fr125,fr13],[36,195804,621531,459216,7385002,612,4408554,2535708,1703529,1924842,72,253984,1731986,3957996,(-763736),(-808056),311292,68688,(-57882),699156]⟩,⟨[fr153,fr156,fr18,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr122,fr123,fr100,fr113,fr126,fr108,fr120],[14,129570,178584,271894,238,1978471,1608507,4064550,904190,587412,28,16884,13308,2382940,(-314244),121058,2525959,525000,974498,9745]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr32,fr2,fr69,fr44,fr70,fr16,fr109,fr81,fr122,fr123,fr100,fr166,fr124,fr79],[108,830866,1377648,24957570,2097468,1836,3218040,1138412,6975180,4531464,216,3214918,2532518,15108344,(-17408264),(-2424168),933876,84337,2660802,(-12885408)]⟩,⟨[fr153,fr156,fr18,fr27,fr8,fr32,fr2,fr69,fr44,fr70,fr16,fr109,fr81,fr123,fr100,fr166,fr125,fr13,fr79,fr108],[216,1661732,2755296,58619272,3672,6436080,28389220,13950360,9062928,432,951102,9417102,17160490,(-4848336),1867752,168674,(-1206495),4194936,341580,13056198]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr122,fr123,fr100,fr166,fr126,fr108,fr120],[124,312126,1581744,41288870,2408204,2108,26800960,36000300,8008540,5202792,248,1542034,3126754,43385880,(-2783304),1072228,417747,8827470,13174652,8665156]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr2,fr69,fr44,fr6,fr16,fr109,fr122,fr123,fr100,fr166,fr126,fr115,fr108,fr120],[660,6070506,8418960,196334114,12817860,11220,191614500,42626100,27692280,1320,858950,14653942,113346440,(-14814360),5707020,18897,24938970,(-16080576),94762740,14737932]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr122,fr123,fr100,fr167,fr124,fr79],[568,5156181,7245408,114869255,11031128,9656,7359884,1960452,36684280,23832144,1136,24300753,5926503,81472074,(-115211104),(-12749328),4911496,100659,18429447,(-94381298)]⟩,⟨[fr153,fr156,fr18,fr27,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr122,fr123,fr100,fr167,fr13,fr120],[1410,10556953,17985960,161816877,23970,34398798,186575510,98154370,91064850,59160780,2820,11459070,78899511,155601940,(-42003900),(-31648860),12192270,2492597,27383610,8040666]⟩,⟨[fr153,fr156,fr18,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr122,fr123,fr100,fr167,fr126,fr108,fr120],[7778,41673882,99216168,151056538,132226,633322950,2731456130,2258147850,502342130,326349324,15556,110418628,269371578,2940507140,(-174584988),67256366,30311508,594790080,432787009,671545517]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr163,fr129,fr79],[1226,11044653,15638856,253817661,23810146,20842,13172407,5540106,73745624,54057642,2452,33762116,14749126,175199172,(-233241960),9172932,10601222,301977,38604816,(-196671958)]⟩,⟨[fr153,fr156,fr27,fr8,fr32,fr2,fr74,fr69,fr44,fr70,fr16,fr109,fr81,fr128,fr100,fr163,fr130,fr13,fr78,fr120],[19912,142060392,3150498284,338504,2162101360,1332752676,211079352,525963496,1201419152,39824,139897320,1071450950,2224099362,148981584,172179064,42225168,(-56901999),386710952,253997472,181832570]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr32,fr2,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr163,fr131,fr120],[5184,29377440,66127104,633900388,100678464,88128,98998056,1146236232,671612772,378714432,10368,151569993,267142034,416716014,801938224,38786688,44826048,18600480,172046793,236018430]⟩,⟨[fr153,fr156,fr3,fr18,fr27,fr17,fr8,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr164,fr129,fr79],[1272,11326962,26369316,16225632,269264006,24703512,21624,13180080,55782804,70950120,2544,34076940,14662102,178056660,(-236916256),9517104,10998984,222699,39101340,(-202793484)]⟩,⟨[fr153,fr156,fr27,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr164,fr130,fr13,fr78],[652,3408110,133136734,11084,6353428,83665076,44082916,42109420,27356616,1304,18404004,31061262,72604492,(-7726128),4878264,5637844,1313075,(-1278504),12662492,8316912]⟩,⟨[fr153,fr18,fr27,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr164,fr131,fr120],[192,2449152,32473324,3728832,3264,7139928,66036696,33681036,12400320,8055936,384,9811059,5780582,11030682,52087312,1436544,1660224,888480,10569459,10224330]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr32,fr2,fr69,fr44,fr70,fr16,fr109,fr81,fr127,fr128,fr100,fr166,fr129,fr79],[108,830866,1377648,24957570,2097468,1836,3218040,1138412,6975180,4531464,216,2234202,2532518,15108344,(-16600208),808056,933876,84337,2660802,(-12885408)]⟩,⟨[fr153,fr156,fr27,fr8,fr2,fr74,fr69,fr44,fr70,fr16,fr109,fr81,fr128,fr100,fr166,fr130,fr13,fr78,fr79,fr108],[288,2454016,73985132,4896,39394628,3218040,18600480,12083904,576,1693296,9515694,22109486,2154816,2490336,105712,(-802377),5593248,3673728,(-6702852),19728858]⟩,⟨[fr153,fr156,fr3,fr18,fr27,fr17,fr8,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr166,fr131,fr108],[324,2850154,4825872,4132944,87758298,6292404,5508,53513468,16099668,16811640,648,1474572,12609962,20275916,7462192,2424168,2801628,74233,2754372,25764444]⟩,⟨[fr153,fr156,fr18,fr27,fr17,fr8,fr39,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr167,fr129,fr79],[568,5156181,7245408,114869255,11031128,9656,7359884,1960452,36684280,23832144,1136,16185847,5926503,81472074,(-110961328),4249776,4911496,100659,18429447,(-94381298)]⟩,⟨[fr153,fr156,fr27,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr167,fr13,fr78,fr120],[1410,10556953,161816877,23970,34398798,186575510,98154370,91064850,59160780,2820,39800070,78899511,155601940,(-31454280),10549620,12192270,2492597,27383610,17985960,8040666]⟩,⟨[fr153,fr156,fr18,fr17,fr8,fr39,fr32,fr2,fr69,fr44,fr6,fr16,fr109,fr81,fr127,fr128,fr100,fr167,fr131,fr120],[12648,72663476,161337888,245636808,215016,754765968,3794455984,1940882564,816871080,530684784,25296,435491031,643018650,865574018,2306918448,94632336,109367256,44393764,485450631,654667242]⟩,⟨[fr153,fr156,fr3,fr18,fr27,fr17,fr8,fr2,fr74,fr69,fr44,fr6,fr16,fr109,fr81,fr157,fr134,fr100,fr79,fr108],[2850,25666968,29571765,36354600,708166060,55349850,48450,390462490,21931840,148817229,144026690,5700,53893500,86523120,218481880,236594,63971100,24643950,(-102939210),184201260]⟩]
private theorem frk8:FQ.allOk 19 frc8=true:=by decide +kernel
@[reducible] private noncomputable def frc9:List FQ.C:=[⟨[fr158,fr36,fr54,fr3,fr159,fr27,fr7,fr34,fr8,fr39,fr2,fr74,fr44,fr6,fr16,fr61,fr55,fr56,fr57,fr58,fr59],[6,558564,343794,387510,55530,1580221,134676,450000,102,350216,1291950,598943,510088,12,7542,4483,116526,76536,22014,51882,215076]⟩,⟨[fr158,fr36,fr54,fr159,fr27,fr7,fr34,fr8,fr32,fr2,fr69,fr35,fr44,fr5,fr70,fr16,fr55,fr56,fr57,fr58,fr60],[6,2380376,57026,55530,1913108,134676,450000,102,1176962,1291950,387510,489152,12,266056,12,1158825,116526,76536,692543,51882,885605]⟩,⟨[fr158,fr54,fr3,fr159,fr27,fr7,fr34,fr8,fr39,fr2,fr74,fr44,fr6,fr160,fr16,fr61,fr56,fr62,fr63,fr64,fr59],[780,32591000,45907788,6660336,168749694,17507880,62223760,13260,8476668,164229740,114541626,67056192,1560,186188,6019650,16967334,9949680,8933535,15148380,6744660,18883215]⟩,⟨[fr158,fr36,fr54,fr159,fr27,fr7,fr34,fr8,fr2,fr74,fr69,fr35,fr44,fr70,fr16,fr61,fr56,fr62,fr63,fr64,fr60],[6,558564,57026,55530,1457655,134676,450000,102,1291950,721509,387510,755208,12,12,35076,455453,76536,353616,116526,51882,430152]⟩,⟨[fr158,fr54,fr3,fr159,fr27,fr34,fr8,fr18,fr2,fr74,fr69,fr44,fr6,fr41,fr160,fr16,fr61,fr55,fr68,fr66,fr59],[78,2967302,4414512,652566,16013439,6312160,1326,994968,16333190,12315693,68526,6677892,156,1750788,23108,350727,2114625,1514838,154635,674466,1669473]⟩,⟨[fr158,fr36,fr54,fr159,fr27,fr7,fr34,fr8,fr2,fr74,fr69,fr35,fr44,fr70,fr16,fr61,fr55,fr56,fr68,fr66,fr60],[6,558564,57026,55530,1457655,134676,450000,102,1291950,721509,387510,755208,12,12,44634,455453,116526,76536,237090,51882,430152]⟩,⟨[fr158,fr54,fr13,fr78,fr3,fr159,fr27,fr7,fr34,fr8,fr39,fr2,fr74,fr44,fr6,fr16,fr61,fr56,fr46,fr77,fr59],[6,343794,116526,17106,387510,55530,1580221,134676,450000,102,350216,1291950,598943,510088,12,825516,4483,59430,558564,51882,215076]⟩,⟨[fr158,fr54,fr159,fr27,fr7,fr34,fr8,fr32,fr2,fr74,fr69,fr44,fr5,fr70,fr16,fr61,fr55,fr56,fr46,fr77,fr60],[6,57026,55530,1376211,134676,450000,102,592320,1291950,47745,387510,12,755208,12,40332,536897,116526,76536,232788,51882,348708]⟩]
private theorem frk9:FQ.allOk 20 frc9=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem rG256y60p1 {P:ℤ} (hp:256≤P):Rules53 .g P ⟨8044652534,5578096649,-15689365966,3440637817,4404050526,-7844684103,-2137440352,1000,132991214,4998697468,0,960,-2303086640,2120,216744797,303386,160701839⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.q.hi
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.bi
  have K:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 0 ζ B J A un ue yn D K ezr erz kwz t l x y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 0 ζ lev B J A un ue yn D K F I ezr erz t y h.oddLimit
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 1 ζ lev B J A un yn D K F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 2 ζ lev B J A un yn D K F I ez ezr erz kwz t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 3 ζ lev B J h.q.he.2 A yn D K F I ez ezr kz kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hL
  have F:=h.q.hX
  have I:=h.q.hi
  have J:=h.q.hv.2
  have K:=h.so
  have M:=h.cz
  have N:=h.bi
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 0 ζ lev N J h.q.hK B K A un uv yn h.q.hc M D F hg y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 1 ζ lev J h.q.hK h.q.ha B K A un uv ue yn h.q.hc M D F hg y s0
  ·rcases h.far1 hg fx t with x|x
   ·rcases hf with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 2 ζ lev I N K A un uv yn cm M D her t y x h.oddLimit s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 3 ζ lev I h.b0 J B K A un av yn h.q.hc M D hg t y x s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 4 ζ lev I N B K A un uv yn cm M D F gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 5 ζ lev I N B K A un uv yn cm M F ef gr her y2 l
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 6 ζ lev I N B K A un uv yn cm M D F gr her z3 y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 7 ζ lev I N B K A un uv yn cm M D F ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 8 ζ lev I N J K A uv yn cm M D F ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hi
  have F:=h.bi
  have I:=h.so
  have J:=h.cz
  have K:=h.q.hv.2
  have N:=h.q.hc
  have Q:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=D;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 0 ζ lev D F K Q B I A uv yn N J hg hs lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 1 ζ lev F K B I A un uv yn N J hg hs lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 2 ζ lev D F Q B I A uv yn N cm J hs rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 3 ζ lev D F K B I A uv yn N J hg hs xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 4 ζ lev D F Q B I A uv ue yn cm J hs rv lmu x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 5 ζ lev D F B I A uv yn cm J hs rv lmu xmu t y g s0
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 9 ζ lev D F B I ut av ue ay cm J hs rv l x y g s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 10 ζ lev F re I uv ue yn cm J hs rv l x y g s0 s01
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 6 ζ lev F K Q B I A un uv yn N J h.q.hL h.q.hX hg hs rv y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 7 ζ lev D F B I A un uv yn cm J hs rv hX lmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pole.1
  have B:=h.q.he.2
  have D:=h.q.hv.2
  have F:=h.q.hX
  have I:=h.q.hL
  have J:=h.cz
  have K:=h.q.hi
  have M:=h.so
  have N:=h.b0
  have Q:=h.bi
  have R:=h.q.hc
  have S:=h.vCases
  have U:=h.mains60
  have V:=h.q.hp
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 11 ζ lev N D B M A uv ay R J hg high.eq hw la y t l x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 12 ζ lev N D B M A uv ay R J I hg high.eq hw la y t x
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 13 ζ lev N D B M A uv ay R J F hg high.eq hw la y t l
   ·rcases splitGap53 V (by decide) (115) with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 14 ζ lev N D B M ut av yn R J I F hg high.eq la y t s0
    ·rcases step53 k (143) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 15 ζ N D B M ut av yn R J I F hg high.eq la y t s0 s1
     ·rcases splitGap53 V (by decide) (116) with s2|s2
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 16 ζ N D B A un uv ay R J I F hg high.eq la y t s1 s2
      ·rcases step53 k (144) with s3|s3
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 17 ζ N D B M ut av yn R J I F hg high.eq la y t s2 s3
       ·rcases splitGap53 V (by decide) (117) with s4|s4
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 18 ζ K N D B A uv ay R J I F hg high.eq la y t s3 s4
        ·rcases step53 k (145) with s5|s5
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 19 ζ N D B M A uv ay R J I F hg high.eq la y t s4 s5
         ·rcases splitGap53 V (by decide) (118) with s6|s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 20 ζ N D B A un uv ay R J I F hg high.eq la y t s5 s6
          ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 21 ζ N D B M A un uv ay R J I F hg high.eq la y t s6
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 22 ζ lev K N D B M A uv ay R J hg high.eq la y t l x
   ·rcases S with s0|⟨s0,s01,s02,s03,s04,s05⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 23 ζ lev N D B M A uv yn R J I hg high.eq la y t x s0
    ·have s06:1≤e:=by have:=K;omega
     rcases splitGap53 V (by decide) (89) with s1|s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 24 ζ lev N D B M A uv ay R J I hg high.eq la y t x s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 25 ζ K N D B M A uv ay R J I hg high.eq la y t x s1
   ·rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s1
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 26 ζ lev Q D B av yn cm J F high.eq high.w2 lm g y t l s0 s11
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 27 ζ lev Q ut av ay cm J F ie high.eq high.w2 g y t l s01 s02 s1
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 28 ζ lev K Q B ut ay cm J F high.eq high.w2 g y t l s1 s11 s15
    ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 29 ζ lev Q B ut av yn cm J F high.eq high.w2 lm g y t l s0 s1
     ·have s16:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 28 ζ lev K Q B ut ay cm J F high.eq high.w2 g y t l s1 s11 s15
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 30 ζ lev K Q ut ay cm J F ie high.eq lm g y t l s0 s01 s02
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 30 ζ lev K Q ut ay cm J F ie high.eq lm g y t l s0 s01 s02
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·rcases h.fix with s1|⟨s1,s11,s12⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s1
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk4 31 ζ lev Q D B av yn cm J I F high.eq high.w2 lm g y7 eq7 s0 s11
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 0 ζ lev Q ut av ay cm J I F ie high.eq high.w2 high.w5 g y7 eq7 s02 s1
      ·have s16:1≤e:=by have:=K;omega
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 1 ζ lev K Q B ut ay cm J I F high.eq high.w2 g y7 eq7 s1 s11 s15
     ·rcases S with s1|⟨s1,s11,s12,s13,s14,s15⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 2 ζ lev Q B ut av yn cm J I F high.eq high.w2 lm g y7 eq7 s0 s1
      ·have s16:1≤e:=by have:=K;omega
       exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 1 ζ lev K Q B ut ay cm J I F high.eq high.w2 g y7 eq7 s1 s11 s15
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 3 ζ lev K Q ut ay cm J I F ie high.eq lm g y7 eq7 s0 s01 s02
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 3 ζ lev K Q ut ay cm J I F ie high.eq lm g y7 eq7 s0 s01 s02
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 4 ζ lev K Q B A un uv ay cm J I F high.eq high.w2 high.w5 g y ge8
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 5 ζ lev N D B M un uv ay J I F high.eq la g cg y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 6 ζ lev N D B M un uv ay J F high.eq la g cg y s0 s1 s12
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f1 frk0 0 s0 s2
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 7 ζ lev Q D B av yn J I F high.eq high.w2 lm g cg y s0 s1 s21
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 8 ζ lev N D B M A un uv ay J I F high.eq la g cg y s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 9 ζ lev K N D B M A uv ay J F high.eq la g cg y s1 s12
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 10 ζ lev Q ut av ay J I F ie high.eq high.w2 g cg y s01 s02 s1 s2
     ·have s26:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 11 ζ lev K Q B ut ay J I F high.eq high.w2 g cg y s1 s2 s21 s25
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 8 ζ lev N D B M A un uv ay J I F high.eq la g cg y s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 9 ζ lev K N D B M A uv ay J F high.eq la g cg y s1 s12
    ·rcases S with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 12 ζ lev Q B ut av yn J I F high.eq high.w2 lm g cg y s0 s1 s2
     ·have s26:1≤e:=by have:=K;omega
      exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 11 ζ lev K Q B ut ay J I F high.eq high.w2 g cg y s1 s2 s21 s25
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 13 ζ lev N D M A uv yn J I F high.eq lm la g cg y s02 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 14 ζ lev N D M A uv yn J F high.eq lm la g cg y s02 s1 s12
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 15 ζ lev K Q ut ay J I F ie high.eq lm g cg y s0 s01 s02 s1
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 13 ζ lev N D M A uv yn J I F high.eq lm la g cg y s02 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 14 ζ lev N D M A uv yn J F high.eq lm la g cg y s02 s1 s12
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 15 ζ lev K Q ut ay J I F ie high.eq lm g cg y s0 s01 s02 s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases U high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 16 ζ lev N D B M un uv ay J I F high.eq la g cg y s0 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 17 ζ lev K Q B M uv av ay cm J high.eq high.w2 g y s0 s1 s12 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 18 ζ lev K Q B M uv ay cm J I F high.eq high.w2 lm g y s0 s1
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 19 ζ lev K N D B M A uv ay J I F high.eq la g cg y s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 20 ζ lev K Q B M ut ay cm J high.eq high.w2 la g y s0 s1 s12 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 21 ζ lev K D B A uv ay cm J I F high.eq high.w2 la g y s02 s1
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 19 ζ lev K N D B M A uv ay J I F high.eq la g cg y s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 22 ζ lev K Q B M ut ay cm J high.eq high.w2 la y s0 s02 s1 s12 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 23 ζ lev K Q B M A uv ay cm J I F high.eq high.w2 lm g y s1
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 24 ζ lev N D M A uv yn J I F high.eq lm la g cg y s02 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 25 ζ lev D M ut uv av yn J high.eq high.w2 lm la cg y s02 s1 s12 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 26 ζ lev Q D M A uv ay cm J I F high.eq high.w2 lm g y s02 s1
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 24 ζ lev N D M A uv yn J I F high.eq lm la g cg y s02 s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 25 ζ lev D M ut uv av yn J high.eq high.w2 lm la cg y s02 s1 s12 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 26 ζ lev Q D M A uv ay cm J I F high.eq high.w2 lm g y s02 s1
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 27 ζ lev K N B M A uv ay J I F high.eq hw high.w2 la g cg y
theorem rG256a62p0 {P:ℤ} (hp:256≤P):Rules53 .g P ⟨612222,321897,-615705,150000,358553,-363201,-103513,2,22446,7,9255,64581,-193674,17,19421,12756,8647⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.hc
  have F:=h.q.hL
  have I:=h.q.hX
  have J:=h.q.hv.2
  have K:=h.cz
  have M:=h.q.hr
  have N:=h.pay.floor
  have Q:=h.q.he.1
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change Zero45 _ _ _ _ _ at cost
  rcases cost with ⟨t,l,x,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩|⟨t,y⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk3 4 ζ A B D K h.bi h.so re ue yn ezr erz kwz t l x y
  ·rcases h.zeros60 with ⟨s0,s01⟩|⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 28 ζ D F I J K N h.q.hv.1 h.bi h.limit re ay lev ez ezr az t y s01
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 29 ζ A B D F I J K h.bi h.limit re yn rb lev ez ezr t y s01
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 30 ζ D F I J K h.bi h.limit ut ay lev ez erz az t y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk5 31 ζ D F I J K M h.bi h.limit ut ay lev ez ezr erz t y s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 0 ζ D F I J K h.bi h.limit ut ay lev ez erz az t y s0 s02 s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 1 ζ A D F I J K h.q.hi h.bi h.limit un ay rb lev ez ezr t y s03
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 2 ζ A D F I J K M h.bi h.limit ut ay lev ez ezr erz t y s03
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 3 ζ D F I J K N h.q.hv.1 h.bi h.limit ut ay rb lev ez ezr az t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 4 ζ B D F I J K h.bi h.limit re ut ay rb lev ez ezr az t y
  ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk6 5 ζ B D F I K N h.q.he.2 h.bi h.so ut av yn lev ez ezr kwz t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  have A:=h.pay.pole.1
  have B:=h.pay.floor
  have D:=h.pay.pos
  have F:=h.q.he.2
  have I:=h.q.ha
  have J:=h.q.hL
  have K:=h.q.hX
  have M:=h.b0
  have N:=h.cz
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨qf,fx⟩:=cost
  change Far45 _ _ _ at qf
  rcases qf with ⟨t,y⟩|⟨t,y⟩|⟨t,j,y⟩|⟨t,j,y⟩|⟨t,y⟩
  ·rcases hf with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 8 ζ A B F J K N h.q.hc h.q.hv.2 h.q.hK h.bi h.so uv av uk yn lev her y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 9 ζ hg A D F I J K N h.q.hc h.q.hK h.bi h.so av yn lev her lf y s0
  ·rcases h.far1 hg fx t with x|x
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 10 ζ B D F J N h.q.hv.2 h.bi h.so ut uv av ay cm lev ef gr her y x
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 11 ζ B D F J K N h.q.hv.2 h.bi h.so ut uv av ay cm lev gr t y x
  ·rcases (show (4*(k-r+w)=2*H∧0≤L)∨3*H≤4*(k-r+w) by have:=h.q.hH;omega) with ⟨z2,l⟩|z3
   ·have y2: -9*H≤yT:=by exact Int.not_lt.mp fun ζ=>FQ.f5 frk1 0 ζ z2 y
    exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 12 ζ B D F K N h.q.hv.2 h.bi h.so ut uv av ay cm lev gr her y l y2
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 13 ζ B D F J K N h.q.hv.2 h.bi h.so ut uv av ay cm lev gr her y z3
  ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 14 ζ B D F J K N h.q.hv.2 h.bi h.so ut uv av ay cm lev ef gr her y
  ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 15 ζ B D F J K N h.q.hv.2 h.bi ut uv av ay cm lev ef gr her t y
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hg ie hk hs hv hL hX cost
  have A:=h.pay.pole.1
  have B:=h.pay.pos
  have D:=h.q.he.2
  have F:=h.q.hc
  have I:=h.b0
  have J:=h.so
  have K:=h.cz
  have N:=h.pay.floor
  have Q:=h.q.hi
  have R:=h.q.ha
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  have rv:2*v≤r:=by have :=h.q.hv;have :=Q;have :=h.q.hr;by_cases t:v=1<;>[have :=hv t;skip]<;>omega
  obtain ⟨M,nu,lmu,xmu,nuq,rest,eqn⟩:=cost
  rcases h.step hg with g|g
  ·specialize eqn g
   simp only[Mode53.spec,gSpec45,pSpec45] at eqn
   rcases eqn with ⟨t,y⟩|⟨t,l,x,y⟩|⟨t,l,x,y⟩|⟨l,x,y⟩
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 0 ζ hg hs A B D F J K R h.bi re av yn lev rv lmu xmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 1 ζ hg hs B D F J K h.q.hv.2 h.bi ut uv av ue ay lev lmu xmu t y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 2 ζ hs A B D F J K R h.bi re av yn rb lev rv xmu t l y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 3 ζ hg hs B D F J K h.bi re ut uv av ay lev rv xmu t l y s0
   ·rcases nu with s0|s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 4 ζ hs A B D J K h.q.hX h.bi re ut av yn cm rb lev rv lmu t y s0
    ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 5 ζ hg hs B D F J K h.bi re ut uv av ay lev rv lmu xmu t y s0
   ·rcases h.fix with s0|⟨s0,s01,s02⟩
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 16 ζ hs A B D J K h.bi re ut ue yn cm lev g l x y s1
     ·have s16:1≤e:=by have:=Q;omega
      have s17:=hv s1
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 17 ζ hs B D J K Q h.bi ut av ay cm lev rv g l x y s11 s17
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 18 ζ hk B D J K h.bi re ut av ue ay cm lev g l x y s01 s02
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with s0|s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 6 ζ hs hL hX A B D F J K R h.bi re av yn lev rv xmu g y s0
   ·exact Int.not_lt.mp fun ζ=>FQ.f20 frk9 7 ζ hs B D F J K h.q.hv.2 h.bi re ut av ue ay lev rv lmu xmu g y s0
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 high cost
  have A:=h.pay.pos
  have B:=h.pay.pole.1
  have D:=h.q.hX
  have F:=h.q.he.2
  have I:=h.pay.floor
  have J:=h.q.hL
  have K:=h.cz
  have M:=h.q.ha
  have N:=h.b0
  have Q:=h.q.hi
  have R:=h.q.hv.2
  have S:=h.mains60
  have U:=h.q.hc
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  have lev:256≤H:=by unfold Level53 at lev;split at lev<;>omega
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 19 ζ A F I K U h.bi re ut av ay lev hg lm la t l x y high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 20 ζ A F J K U h.bi re ut av ay lev hg lm la lb t x y high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 21 ζ A D F K M U h.bi ut av yn lev hg lm la lb t l y high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 22 ζ A D F I J K M N U h.q.hv.1 ut av yn lev hg la t y high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 23 ζ A B F I K U h.bi ut av yn lev hg lm la t l x y high.eq
   ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 24 ζ A F J K M N Q U h.q.hv.1 ut av yn lev hg la t x y high.eq
   ·rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
    ·rcases h.fix with s1|⟨s1,s11,s12⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 25 ζ A D K M R h.bi av yn cm lev lm g t l y s01 s1 high.w2 high.w5
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 26 ζ D F I K M R h.bi av yn cm lev lm g t l y s01 high.eq high.w2
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 27 ζ D K M R h.bi ut av yn cm lev g t l y s01 s02 s03 high.eq high.w2
    ·rcases h.vCases with s1|⟨s1,s11,s12,s13,s14,s15⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 28 ζ D F K h.bi ut ay cm lev lm g t l y s0 s01 s03 s1 high.eq high.w2
     ·have s16:1≤e:=by have:=Q;omega
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 29 ζ D F K R h.bi ut av ay cm lev g t l y s03 s1 s11 high.w2 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 30 ζ D K M R h.bi ut av yn cm lev lm g t l y s03 s04 high.w2 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk7 31 ζ D K M R h.bi ut av yn cm lev lm g t l y s03 s04 high.w2 high.w5
   ·rcases se g t with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 0 ζ A D F J K M R h.bi av yn cm lev lm g t y7 s01 high.w2 high.w5
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 1 ζ D J K M R h.bi ut av yn cm lev lm la g t y7 s02 s03 high.w5
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 2 ζ A D F J K R h.bi ut av yn cm lev lm g t y7 s03 high.w2 high.w5
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 3 ζ A D J K M R h.bi ut av yn cm lev lm g t y7 s03 high.w2 high.w5
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 3 ζ A D J K M R h.bi ut av yn cm lev lm g t y7 s03 high.w2 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 4 ζ D F I J K M R h.bi ut av yn cm lev lm g y ge8 high.w2 high.w5
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb2 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 5 ζ A D F J K M h.bi ut av yn lev lm la g cg y s01 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 6 ζ A D F K M R h.bi ut av yn lev lm la g cg y s01 s12 high.w5
    ·rcases h.fix with s2|⟨s2,s21,s22⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 7 ζ A D F J K M R h.bi av yn lev lm g cg y s01 s1 high.w2 high.w5
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 7 ζ A D F J K M R h.bi av yn lev lm g cg y s01 s1 high.w2 high.w5
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 8 ζ A B D F J K h.bi ut av yn lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 9 ζ A B D F K R h.bi ut av yn lev lm la g cg y s03 s1 s12
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 10 ζ A D J K M R h.bi ut av yn lev lm g cg y s02 s1 high.w2 high.w5
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 11 ζ A D F J K R h.bi ut av ay lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 12 ζ A D F K R h.bi ut av ay lev lm la cg y s03 s1 s12 high.eq high.w2
    ·rcases h.vCases with s2|⟨s2,s21,s22,s23,s24,s25⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 13 ζ A D F J K R h.bi ut av yn lev lm g cg y s03 s1 high.w2 high.w5
     ·have s26:1≤e:=by have:=Q;omega
      exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 14 ζ A D F J K h.bi ut av yn lev lm g cg y s03 s1 s21 high.w2 high.w5
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 15 ζ A D F J K M h.bi ut av yn lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 16 ζ A D F K M R h.bi ut av yn lev lm la g cg y s03 s12 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 17 ζ A D J K M R h.bi ut av yn lev lm g cg y s03 s1 high.w2 high.w5
   ·rcases top with s1|⟨s1,s12⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 15 ζ A D F J K M h.bi ut av yn lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 16 ζ A D F K M R h.bi ut av yn lev lm la g cg y s03 s12 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 17 ζ A D J K M R h.bi ut av yn lev lm g cg y s03 s1 high.w2 high.w5
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   have top:=hb3 g
   rcases S high with ⟨s0,s01⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03⟩|⟨s0,s01,s02,s03,s04⟩|⟨s0,s01,s02,s03,s04⟩
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 18 ζ A D F J K M h.bi ut av yn lev lm la g cg y s01 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 19 ζ A F K R h.bi re ut av ay lev lm la cg y s01 s1 s12 s13 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 20 ζ A D F J K M R h.bi av yn lev lm la g cg y s01 s1 high.w5
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 21 ζ A B D F J K h.bi ut av yn lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 22 ζ A F K M R h.bi ut av yn lev lm la g cg y s03 s1 s12 s13
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 23 ζ D F J K M R h.bi ut av yn lev lm la g cg y s03 s1 high.w5
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 24 ζ A D F J K R h.bi ut av ay lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 25 ζ A F K h.bi re ut av ay lev lm la cg y s03 s1 s12 s13 high.eq high.w2
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 26 ζ A B D F J K h.bi ut av yn lev lm la g cg y s03 s1 high.w2
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 27 ζ A D F J K M h.bi ut av yn lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 28 ζ A F K M R h.bi ut av yn lev lm la g cg y s03 s12 s13 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 29 ζ A D J K M R h.bi ut av yn lev lm la g cg y s03 s1 high.w5
   ·rcases top with s1|⟨s1,s12,s13⟩|s1
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 27 ζ A D F J K M h.bi ut av yn lev lm la g cg y s03 s1 high.eq
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 28 ζ A F K M R h.bi ut av yn lev lm la g cg y s03 s12 s13 high.w5
    ·exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 29 ζ A D J K M R h.bi ut av yn lev lm la g cg y s03 s1 high.w5
  ·have y:=rest (by have:=h.q.hH;omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f19 frk8 30 ζ A B D F J K h.bi re ut av yn lev lm la lb cg y high.eq high.w2
