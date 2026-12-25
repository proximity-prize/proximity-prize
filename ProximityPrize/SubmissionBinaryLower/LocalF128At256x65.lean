import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1844988375 (.sub (.v 0) (.v 1))) (.mul 1754765740 (.v 1))) (.mul (-1648080002) (.v 2))) (.mul 400776380 (.v 3))) (.mul 960988897 (.sub (.v 4) (.v 5)))) (.mul (-1361758257) (.v 6))) (.mul (-124899274) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 24775198 (.v 9))) (.mul 334084937 (.v 10))) (.mul 10000 (.v 11))) (.mul 44769469 (.v 12))) (.mul 11870376 (.v 13))) (.mul 15612409 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr8:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr9:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr10:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr11:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fr17:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr19:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr20:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr21:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr22:FQ.R:=.le (.k 0) (.sub (.v 15) (.v 16))
private noncomputable def fr23:FQ.R:=.le (.sub (.v 15) (.v 16)) (.v 15)
private noncomputable def fr24:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr25:FQ.R:=.le (.k 256) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr26:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr27:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr28:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr29:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr30:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr31:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr32:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr33:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr34:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr35:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr36:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr37:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr38:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr39:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr40:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr43:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr44:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr45:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr46:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr47:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr48:FQ.R:=.le (.v 3) (.k 71)
private noncomputable def fr49:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr50:FQ.R:=.le (.add (.k 71) (.k 1)) (.v 3)
private noncomputable def fr51:FQ.R:=.le (.v 9) (.k 974)
private noncomputable def fr52:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr53:FQ.R:=.le (.v 7) (.neg (.k 7))
private noncomputable def fr54:FQ.R:=.le (.add (.neg (.k 7)) (.k 1)) (.v 7)
private noncomputable def fr55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr56:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr57:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr58:FQ.R:=.le (.v 15) (.k 2)
private noncomputable def fr59:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 15)
private noncomputable def fr60:FQ.R:=.le (.v 9) (.k 975)
private noncomputable def fr61:FQ.R:=.le (.add (.k 975) (.k 1)) (.v 9)
private noncomputable def fr62:FQ.R:=.le (.v 3) (.k 72)
private noncomputable def fr63:FQ.R:=.le (.add (.k 72) (.k 1)) (.v 3)
private noncomputable def fr64:FQ.R:=.le (.add (.k 974) (.k 1)) (.v 9)
private noncomputable def fr65:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr66:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr67:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fr68:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 31))
private noncomputable def fr69:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr70:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fr71:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 256 (.neg (.k 2)))
private noncomputable def fr72:FQ.R:=.le (.mul 2 (.add (.k 31) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr73:FQ.R:=.le (.mul 256 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr74:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr75:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr76:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fr77:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul 2 (.k 0))
private noncomputable def fr78:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr79:FQ.R:=.le (.add (.sub (.v 15) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr80:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr81:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def fr82:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr83:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr84:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr85:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr86:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1844988375 (.sub (.v 0) (.v 1))) (.mul 1754765740 (.v 1))) (.mul (-1648080002) (.v 2))) (.mul 400776380 (.v 3))) (.mul 960988897 (.sub (.v 4) (.v 5)))) (.mul (-1361758257) (.v 6))) (.mul (-124899274) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 2447019879 (.v 6))) (.mul 24775198 (.v 9))) (.mul 334084937 (.v 10))) (.mul (-683053285) (.v 11))) (.mul 10000 (.v 12))) (.mul 44769469 (.v 13))) (.mul 11870376 (.v 14))) (.mul 15612409 (.v 15))) (.k 0)
private noncomputable def fr87:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fr88:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr89:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr90:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr91:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr92:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr93:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 15)
private noncomputable def fr94:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr95:FQ.R:=.le (.add (.v 16) (.mul 2 (.v 11))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr96:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr97:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr98:FQ.R:=.le (.sub (.add (.mul 2 (.v 11)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr99:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr100:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr101:FQ.R:=.le (.mul (-15) (.k 256)) (.v 15)
private noncomputable def fr102:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr103:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def fr104:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr105:FQ.R:=.le (.mul (-10) (.k 256)) (.v 15)
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr107:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr108:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr109:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr111:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fr112:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr113:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr114:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def fr115:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def fr116:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr117:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr118:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr119:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr120:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr121:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr122:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr123:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def fr124:FQ.R:=.le (.mul 30 (.k 256)) (.v 15)
private noncomputable def fr125:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr126:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr127:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr128:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr129:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fr130:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr131:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr132:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 5 (.v 16))) (.v 15)
private noncomputable def fr133:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr134:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr135:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 256))
private noncomputable def fr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 256))
private noncomputable def fr137:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr138:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr139:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr140:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr141:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 114))
private noncomputable def fr142:FQ.R:=.le (.v 4) (.k 230)
private noncomputable def fr143:FQ.R:=.le (.mul 2 (.add (.k 114) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr144:FQ.R:=.le (.mul (-13) (.k 256)) (.v 15)
private noncomputable def fr145:FQ.R:=.le (.add (.k 230) (.k 1)) (.v 4)
private noncomputable def fr146:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 115))
private noncomputable def fr147:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.add (.k 115) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr149:FQ.R:=.le (.v 3) (.k 141)
private noncomputable def fr150:FQ.R:=.le (.add (.k 141) (.k 1)) (.v 3)
private noncomputable def fr151:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr152:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr153:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr155:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr156:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr157:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr158:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr159:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr160:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr161:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr162:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr163:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr164:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr165:FQ.R:=.le (.mul (-12) (.k 256)) (.v 15)
private noncomputable def fr166:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr167:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr168:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def fr169:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr170:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr171:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr172:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr173:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr174:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr175:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr176:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr177:FQ.R:=.le (.v 9) (.k 829)
private noncomputable def fr178:FQ.R:=.le (.add (.k 829) (.k 1)) (.v 9)
private noncomputable def fr179:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr180:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr181:FQ.R:=.le (.v 3) (.k 213)
private noncomputable def fr182:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr183:FQ.R:=.le (.add (.k 213) (.k 1)) (.v 3)
private noncomputable def fr184:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr185:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr186:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr187:FQ.R:=.le (.mul (-9) (.k 256)) (.v 15)
private noncomputable def fr188:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr189:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr190:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr191:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fr192:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr193:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr194:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def fr195:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr196:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1874115078 (.sub (.v 0) (.v 1))) (.mul 1745051683 (.v 1))) (.mul (-1638890146) (.v 2))) (.mul 379739633 (.v 3))) (.mul 974463391 (.sub (.v 4) (.v 5)))) (.mul (-1354196004) (.v 6))) (.mul (-98362578) (.sub (.v 7) (.v 5)))) (.mul 313928098 (.v 8))) (.mul 24637703 (.v 9))) (.mul 379802191 (.v 10))) (.mul 10000 (.v 11))) (.mul 44973642 (.v 12))) (.mul 17440449 (.v 13))) (.k 0)
private noncomputable def fr197:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def fr198:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 14)
private noncomputable def fr199:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr200:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr201:FQ.R:=.le (.v 14) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr202:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul 2 (.v 7)))
private noncomputable def fr203:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr204:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.sub (.add (.v 14) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr205:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 14))
private noncomputable def fr206:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr207:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 14)
private noncomputable def fr208:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr209:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 14)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr210:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 14))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr211:FQ.R:=.le (.v 14) (.k 2)
private noncomputable def fr212:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 14)
private noncomputable def fr213:FQ.R:=.eq (.v 14) (.k 1)
private noncomputable def fr214:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 14)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 14))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 14)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr215:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fr216:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1874115078 (.sub (.v 0) (.v 1))) (.mul 1745051683 (.v 1))) (.mul (-1638890146) (.v 2))) (.mul 379739633 (.v 3))) (.mul 974463391 (.sub (.v 4) (.v 5)))) (.mul (-1354196004) (.v 6))) (.mul (-98362578) (.sub (.v 7) (.v 5)))) (.mul 313928098 (.v 8))) (.mul 10 (.v 6))) (.mul 24637703 (.v 9))) (.mul 379802191 (.v 10))) (.mul (-703100030) (.v 11))) (.mul 10000 (.v 12))) (.mul 44973642 (.v 13))) (.mul 17440449 (.v 14))) (.k 0)
private noncomputable def fr217:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr218:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr219:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 256))) (.v 14)
private noncomputable def fr220:FQ.R:=.le (.add (.v 15) (.mul 2 (.v 11))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr221:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr222:FQ.R:=.le (.mul (-15) (.k 256)) (.v 14)
private noncomputable def fr223:FQ.R:=.le (.mul (-10) (.k 256)) (.v 14)
private noncomputable def fr224:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 15) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fr225:FQ.R:=.le (.v 15) (.k 256)
private noncomputable def fr226:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def fr227:FQ.R:=.le (.v 15) (.mul 2 (.k 256))
private noncomputable def fr228:FQ.R:=.le (.mul 6 (.k 256)) (.v 14)
private noncomputable def fr229:FQ.R:=.le (.v 15) (.mul 3 (.k 256))
private noncomputable def fr230:FQ.R:=.le (.mul 30 (.k 256)) (.v 14)
private noncomputable def fr231:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr232:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr233:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 5 (.v 16))) (.v 14)
private noncomputable def fr234:FQ.R:=.le (.sub (.v 15) (.k 256)) (.v 13)
private noncomputable def fr235:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 5 (.v 15))) (.v 14)
private noncomputable def fr236:FQ.R:=.le (.v 15) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr237:FQ.R:=.le (.mul 4 (.v 11)) (.v 13)
private noncomputable def fr238:FQ.R:=.le (.mul 4 (.v 11)) (.v 15)
private noncomputable def fr239:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 15)) (.v 4))
private noncomputable def fr240:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def fr241:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr242:FQ.R:=.le (.mul (-13) (.k 256)) (.v 14)
private noncomputable def fr243:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr244:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr245:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr246:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr247:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr248:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr249:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fr250:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def fr251:FQ.R:=.le (.k 2) (.v 15)
private noncomputable def fr252:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr253:FQ.R:=.le (.v 4) (.k 180)
private noncomputable def fr254:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr255:FQ.R:=.le (.add (.mul 3 (.sub (.v 15) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr256:FQ.R:=.le (.mul (-12) (.k 256)) (.v 14)
private noncomputable def fr257:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 84))
private noncomputable def fr258:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def fr259:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul 2 (.v 9))
private noncomputable def fr260:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr261:FQ.R:=.le (.v 9) (.k 834)
private noncomputable def fr262:FQ.R:=.le (.add (.k 834) (.k 1)) (.v 9)
private noncomputable def fr263:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr264:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def fr265:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr266:FQ.R:=.le (.mul (-9) (.k 256)) (.v 14)
private noncomputable def fr267:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr268:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1845412394 (.sub (.v 0) (.v 1))) (.mul 1726505715 (.v 1))) (.mul (-2498390439) (.v 2))) (.mul 399731729 (.v 3))) (.mul 961923459 (.sub (.v 4) (.v 5)))) (.mul (-1361648168) (.v 6))) (.mul (-125251364) (.sub (.v 7) (.v 5)))) (.mul 275827199 (.v 8))) (.mul 24773197 (.v 9))) (.mul 334750477 (.v 10))) (.mul 405157071 (.v 11))) (.mul 43872834 (.v 12))) (.mul 11976778 (.v 13))) (.mul 15656420 (.v 14))) (.k 0)
private noncomputable def fr269:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 32))
private noncomputable def fr270:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr271:FQ.R:=.le (.mul 2 (.add (.k 32) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr272:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1845412394 (.sub (.v 0) (.v 1))) (.mul 1726505715 (.v 1))) (.mul (-2498390439) (.v 2))) (.mul 399731729 (.v 3))) (.mul 961923459 (.sub (.v 4) (.v 5)))) (.mul (-1361648168) (.v 6))) (.mul (-125251364) (.sub (.v 7) (.v 5)))) (.mul 275827199 (.v 8))) (.mul 1950586824 (.v 6))) (.mul 24773197 (.v 9))) (.mul 334750477 (.v 10))) (.mul (-681106284) (.v 11))) (.mul 405157071 (.v 12))) (.mul 43872834 (.v 13))) (.mul 11976778 (.v 14))) (.mul 15656420 (.v 15))) (.k 0)
private noncomputable def fr273:FQ.R:=.le (.v 16) (.sub (.mul 4 (.v 11)) (.k 256))
private noncomputable def fr274:FQ.R:=.le (.mul 4 (.v 11)) (.v 16)
private noncomputable def fr275:FQ.R:=.le (.v 16) (.k 0)
private noncomputable def fr276:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 16)
private noncomputable def frc0:List FQ.C:=[⟨[fr196,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14],[1,313928098,732191521,129063395,10000,24637703,379802191,341342862,534757951,341342862,478095191,7020,(-379732613),44973642,17440449]⟩,⟨[fr196,fr45,fr46],[0,1,1]⟩,⟨[fr196,fr1,fr16,fr28,fr2,fr3,fr4,fr5,fr30,fr69,fr32,fr11,fr66,fr67,fr215],[4,1255712392,179894568,1754069672,5226108980,516253580,40000,98550812,1519208764,465985724,3662714344,1446423120,3504403252,207083635,69761796]⟩]
private theorem frk0:FQ.allOk 14 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,15000000020,691364810,90222635,10000,24775198,334084937,298364347,537725276,298364347,525668634,7020,(-400769360),44769469,11870376,15612409]⟩,⟨[fr0,fr45,fr46],[0,1,1]⟩,⟨[fr0,fr18,fr32,fr66,fr67,fr68],[0,4,4,4,1,4]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr5,fr30,fr69,fr32,fr11,fr66,fr70,fr71],[4,60000000080,179077876,47481504,1716760260,5302274620,360890540,40000,99100792,1336339748,671678996,3730272768,1431023620,3344358492,62449636,274042901]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr5,fr70,fr72,fr73,fr52,fr74,fr46],[1,15000000020,44769469,11870376,350443416,1319312721,85002583,175225218,10000,24775198,15612409,1011314841,184317985,947179130,836089623,334084937]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr66,fr70,fr72,fr73,fr52,fr74,fr75],[1,15000000020,44769469,11870376,1754758720,90222635,10000,24775198,334084937,7020,15612409,1361758257,271928839,1648080002,836089623,525675654]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr66,fr70,fr72,fr73,fr52,fr74,fr75],[1,15000000020,44769469,11870376,1754758720,90222635,10000,24775198,334084937,7020,15612409,1361758257,271928839,1648080002,836089623,525675654]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr18,fr42,fr43,fr4,fr5,fr6,fr32,fr67,fr70,fr74,fr78],[4,60000000080,179077876,47481504,4656394866,5092440370,2362640014,2723530554,40000,99100792,1336339748,790638162,274042901,62449636,3344358492,6067889046]⟩,⟨[fr0,fr46,fr45],[0,1,1]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr67,fr70,fr55,fr82,fr74,fr83,fr84],[4,60000000080,179077876,47481504,7019062960,360890540,40000,99100792,1336339748,274042901,62449636,6592320008,2723530554,3344358492,5447033028,6067889046]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr11,fr67,fr70,fr55,fr74,fr83,fr85],[4,60000000080,179077876,47481504,4916360344,360890540,40000,99100792,1336339748,2102702616,274042901,62449636,(-957443716),3344358492,5447033028,3344358492]⟩,⟨[fr196,fr1,fr16,fr18,fr117,fr3,fr4,fr197,fr198,fr32,fr9,fr10,fr24,fr25,fr199,fr200],[36,11301411528,1619051112,29134434450,9754399454,4646282220,360000,127352926,3925374836,5442257746,6083730470,33299693092,31016484536,5617700893,627856164,759604382]⟩,⟨[fr196,fr1,fr16,fr28,fr2,fr3,fr4,fr201,fr6,fr30,fr31,fr32,fr9,fr25,fr199,fr202],[6,1883568588,269841852,591915666,2240664382,774380370,60000,5825137626,472329045,623874357,49275406,5233179840,2300080518,1576863670,104642694,5825137626]⟩,⟨[fr196,fr1,fr16,fr2,fr18,fr117,fr3,fr4,fr201,fr21,fr30,fr10,fr25,fr199,fr45,fr203],[4,1255712392,179894568,1519968656,2196797704,1231913230,516253580,40000,492754060,301473782,1752201626,4868933204,244637529,69761796,232992862,49275406]⟩,⟨[fr196,fr1,fr16,fr28,fr2,fr18,fr3,fr4,fr201,fr6,fr7,fr9,fr10,fr25,fr199,fr204],[4,1255712392,179894568,739103010,2505476776,2307047368,516253580,40000,1478262180,1519208764,3504403252,3504403252,926900724,244637529,69761796,49275406]⟩,⟨[fr196,fr1,fr16,fr18,fr15,fr3,fr4,fr6,fr21,fr30,fr8,fr10,fr25,fr199,fr205,fr206],[4,1255712392,179894568,225893784,56160,516253580,40000,526963386,259767306,992245378,1519912496,3390727184,244637529,69761796,739103010,49275406]⟩,⟨[fr196,fr34,fr18,fr19,fr42,fr43,fr207,fr24,fr25,fr208],[0,1,51,43,2,2,1,4,1,1]⟩,⟨[fr196,fr1,fr16,fr2,fr18,fr3,fr4,fr201,fr6,fr7,fr9,fr25,fr199,fr209,fr210,fr211],[600,188356858800,26984185200,455091742625,573008585780,77438037000,6000000,250180743895,227881314600,1030682185580,778171336690,31475051770,10464269400,5825137626,1044115516,200168533445]⟩,⟨[fr196,fr1,fr16,fr3,fr4,fr201,fr30,fr32,fr25,fr199,fr45,fr210,fr53,fr212,fr60,fr52],[196,61529907208,8814833832,25296425420,1960000,132711896352,85857879674,241200955034,36285213481,3418328004,11416650238,4844292350,384365574356,205376281602,9703887262,80021513582]⟩,⟨[fr196,fr212,fr213],[0,1,1]⟩,⟨[fr196,fr1,fr16,fr2,fr18,fr3,fr4,fr201,fr6,fr7,fr9,fr199,fr53,fr212,fr61,fr62],[2,627856196,89947284,3241979815,2139003724,258126790,20000,248123551,759604382,3664582390,2708392008,34880898,1452437484,248123551,49275406,496233062]⟩,⟨[fr196,fr1,fr16,fr2,fr3,fr4,fr201,fr6,fr30,fr32,fr9,fr199,fr209,fr210,fr212,fr63],[340,106735553320,15291038280,465876578525,43881554300,3400000,247991011855,95405330520,33727414420,326803202060,115209723790,5929752660,2671410286,1011332816,49448181215,62950103540]⟩,⟨[fr196,fr1,fr16,fr28,fr2,fr3,fr4,fr201,fr6,fr30,fr32,fr9,fr25,fr199,fr209,fr54],[4,1255712392,179894568,89626018,4574608552,516253580,40000,3942032480,1241786754,277422010,3606001352,1474779616,244637529,69761796,49275406,1044115516]⟩,⟨[fr196,fr1,fr16,fr28,fr2,fr3,fr4,fr201,fr6,fr7,fr31,fr32,fr9,fr25,fr199,fr214],[240,75342743520,10793674080,67365158835,180887064754,30975214800,2400000,203879816910,90449237088,89893354464,29303698,92824441080,150254596980,14531733250,4185707760,2912568813]⟩,⟨[fr216,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr7,fr30,fr96,fr91,fr92,fr67,fr219,fr98],[12,539683704,16250351928,4326535804,363648104,1912408844,120000,295652436,10619089204,4557626292,12017046376,3767137176,20181174016,3727655555,209285388,12425618600]⟩,⟨[fr216,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr7,fr30,fr96,fr91,fr92,fr67,fr219,fr98],[12,539683704,16250351928,4326535804,363648104,1912408844,120000,295652436,10619089204,4557626292,12017046376,3767137176,20181174016,3727655555,209285388,12425618600]⟩,⟨[fr216,fr87,fr28,fr2,fr19,fr42,fr43,fr13,fr5,fr30,fr96,fr91,fr99,fr221,fr100,fr222],[12,539683704,8494796512,27371243608,10619089204,363648104,1912408844,120000,295652436,4557626292,1397957172,3767137176,4670063184,7755555416,183014477,209285388]⟩,⟨[fr216,fr1,fr2,fr3,fr43,fr13,fr5,fr6,fr7,fr8,fr102,fr121,fr122,fr230,fr52,fr75],[1,313928098,390848659,129059880,3515,10000,24637703,379802191,478095181,1354195994,(-379732603),703100030,44973642,17440449,1638876086,478091666]⟩,⟨[fr216,fr1,fr28,fr18,fr42,fr43,fr13,fr5,fr21,fr30,fr8,fr125,fr121,fr122,fr230,fr78],[6,1883568588,7030432408,4227608300,364838529,1139218899,60000,147826218,395764970,2278813146,698978586,2376018395,4218600180,269841852,104642694,7677098616]⟩,⟨[fr216,fr28,fr57,fr231],[0,1,1,1]⟩,⟨[fr216,fr1,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr102,fr121,fr122,fr230,fr55,fr74,fr232],[3,941784294,956183332,4188038601,90912026,478102211,30000,73913109,1139406573,(-183014477),2109300090,134920926,52321347,3004261594,2628302439,3106404650]⟩,⟨[fr216,fr128,fr121],[0,1,1]⟩,⟨[fr216,fr28,fr57,fr231],[0,1,1,1]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr121,fr140,fr242,fr145,fr52,fr74],[12,3767137176,539683704,16250351928,16752154404,363648104,1912408844,120000,295652436,4557626292,8437200360,(-183014477),209285388,12425618600,12017046376,10513209756]⟩,⟨[fr216,fr1,fr87,fr28,fr19,fr42,fr43,fr13,fr5,fr6,fr121,fr154,fr246,fr247,fr248,fr74],[12,3767137176,539683704,16250351928,12017046376,363648104,1912408844,120000,295652436,4557626292,8437200360,(-183014477),209285388,28769200780,12425618600,10513209756]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr121,fr154,fr246,fr249,fr52,fr74,fr46],[12,3767137176,539683704,16250351928,16752154404,363648104,1912408844,120000,295652436,8437200360,(-183014477),209285388,12425618600,12017046376,10513209756,4557626292]⟩]
private theorem frk1:FQ.allOk 15 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr216,fr28,fr249,fr156],[0,1,1,1]⟩,⟨[fr268,fr1,fr2,fr3,fr43,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr12,fr13,fr14,fr15],[2,551654398,2178132327,237806338,7020,810314142,49546394,669500954,1448438293,224919937,1448431273,1049945126,(-799449418),87745668,23953556,31312840]⟩,⟨[fr268,fr45,fr46],[0,1,1]⟩,⟨[fr268,fr18,fr32,fr66,fr67,fr68],[0,4,4,4,1,4]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr5,fr6,fr30,fr69,fr66,fr70,fr52,fr71],[4,1103308796,175491336,47907112,5446592672,1459402108,475626716,1620628284,99092788,715623904,623378004,2099932372,3346688380,62625680,9993561756,273040979]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr5,fr70,fr52,fr72,fr73,fr74,fr46],[12,3309926388,526474008,143721336,4199780504,15845151612,673052224,2099932372,4861884852,297278364,187877040,21580955780,12139997512,2215876441,10040065140,4017005724]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr66,fr70,fr52,fr72,fr73,fr74,fr75],[4,1103308796,175491336,47907112,6905994780,475626716,1620628284,99092788,1339001908,28080,62625680,9993561756,5446592672,1088607189,3346688380,2099932372]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr43,fr4,fr5,fr6,fr70,fr52,fr72,fr73,fr74,fr75],[4,1103308796,175491336,47907112,6905994780,475612676,14040,1620628284,99092788,1339001908,62625680,9993505596,5446592672,1088607189,3346688380,2099890252]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr18,fr42,fr43,fr4,fr5,fr6,fr32,fr67,fr70,fr74,fr78],[4,1103308796,175491336,47907112,4658311120,1687961300,2247683660,2723310376,1620628284,99092788,1339001908,788281552,273040979,62625680,3346688380,6069998756]⟩,⟨[fr268,fr46,fr45],[0,1,1]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr67,fr70,fr55,fr82,fr74,fr83,fr84],[4,1103308796,175491336,47907112,6906022860,475626716,1620628284,99092788,1339001908,273040979,62625680,9993561756,2723310376,3346688380,5446592672,6069998756]⟩,⟨[fr268,fr67,fr55,fr83,fr85,fr269],[0,1,(-4),4,4,4]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr5,fr6,fr11,fr70,fr55,fr74,fr83,fr85,fr71],[4,1103308796,175491336,47907112,4806090488,475626716,1620628284,99092788,1339001908,2099932372,62625680,2447008632,3346688380,5446592672,3346688380,273040979]⟩,⟨[fr268,fr1,fr16,fr17,fr34,fr2,fr3,fr4,fr5,fr6,fr70,fr55,fr74,fr270,fr271,fr73],[4,1103308796,175491336,47907112,28080,6906022860,475626716,1620628284,99092788,1339001908,62625680,9993561756,3346688380,2099932372,5446620752,1088614209]⟩]
private theorem frk2:FQ.allOk 15 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr6,fr30,fr31,fr32,fr9,fr25,fr26,fr33],[6,90000000120,268616814,71222256,325583508,2522657432,541335810,60000,6127077684,53242851,762057267,49550396,5801452056,2043513978,1785367865,93674454,6127077684]⟩,⟨[fr0,fr1,fr16,fr17,fr34,fr2,fr18,fr3,fr4,fr29,fr6,fr30,fr9,fr10,fr25,fr26,fr35],[2,30000000040,89538938,23740752,619393990,674365916,2646405064,180445270,20000,247751980,513251577,154918297,681171326,2537863188,167116808,31224818,24775198]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr18,fr3,fr4,fr6,fr30,fr9,fr10,fr39,fr25,fr26,fr40,fr41],[2,30000000040,89538938,23740752,674337836,1903121044,180445270,20000,637141607,31028267,805061356,1794579168,28080,167116808,31224818,371613930,24775198]⟩,⟨[fr0,fr34,fr18,fr19,fr42,fr43,fr39,fr24,fr25,fr44],[0,1,51,43,2,2,1,4,1,1]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr6,fr7,fr32,fr9,fr25,fr26,fr47,fr48],[2,30000000040,89538938,23740752,480155806,1429766756,180445270,20000,1982015840,668169874,681171326,942809432,1176675286,275906951,31224818,24775198,435160572]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr4,fr21,fr30,fr32,fr26,fr45,fr47,fr49,fr50,fr51,fr52,fr53],[2378,35670000047560,106461797282,28227754128,214549426030,23780000,1964550795698,994110561747,970947548008,37126308602,199656581561,9560930256,50991628032,2038601453488,113181323764,2948186696748,1697297118284]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr30,fr26,fr45,fr47,fr50,fr51,fr52,fr54],[120,1800000002400,5372336280,1424445120,155795812735,24761543038,10826716200,1200000,121842849680,50165377380,1873489080,10075184940,1523035621,41568983560,73047482,197769600240,69870042340]⟩,⟨[fr0,fr34,fr19,fr25,fr47,fr49,fr51,fr55,fr56,fr57],[0,10,135,20,1,1,5,(-135),65,80]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr18,fr3,fr4,fr29,fr6,fr7,fr9,fr26,fr47,fr49,fr50,fr58],[340,5100000006800,15221619460,4035927840,320995244485,329048716500,30675695900,3400000,65621359275,113588878580,605125445360,444697958590,5308219060,2556341954,1103627804,91566873360,122331579985]⟩,⟨[fr0,fr1,fr16,fr17,fr3,fr4,fr29,fr6,fr7,fr32,fr9,fr26,fr49,fr50,fr53,fr59,fr60],[23,345000000460,1029697787,273018648,2075120605,230000,3203984,7683953551,260296981,18415481736,9745179155,359085407,631955804,21569014248,28438874034,9482541044,1326037858]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr6,fr7,fr9,fr26,fr53,fr59,fr61,fr62],[1,15000000020,44769469,11870376,537718256,1405267930,90222635,10000,349497810,334084937,811990379,824040001,15612409,686945998,349497810,24775198,161270344]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr29,fr6,fr30,fr32,fr9,fr26,fr47,fr49,fr59,fr63],[340,5100000006800,15221619460,4035927840,485519602735,30675695900,3400000,230145717525,87102884760,26485993820,329048716500,115649242090,5308219060,2556341954,1103627804,42192778265,91566873360]⟩,⟨[fr0,fr1,fr16,fr17,fr2,fr3,fr4,fr29,fr6,fr30,fr32,fr9,fr26,fr47,fr50,fr64,fr54],[250,3750000005000,11192367250,2967594000,381058099736,22555658750,2500000,197874220160,62957606385,20563627865,244124850480,83947575010,3903102250,2473427752,58619524080,1246943996,75606275700]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr6,fr7,fr32,fr9,fr10,fr25,fr26,fr65],[1,15000000020,44769469,11870376,270249597,748244286,90222635,10000,867131930,334084937,340585663,411061328,588337643,30171694,83558404,15612409,12387599]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr20,fr67,fr70,fr52,fr74,fr79,fr40],[3,45000000060,134308407,35611128,4010949177,836263215,527534927,798202832,30000,1002254811,74325594,994987304,46837227,1751428678,2508268869,6241315432,3157820513]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr67,fr70,fr52,fr74,fr79,fr40,fr38],[3,45000000060,134308407,35611128,3899460786,2025472719,378883739,649551644,30000,1002254811,994987304,46837227,2346033430,2508268869,7430524936,3157820513,37162797]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr20,fr67,fr70,fr52,fr74,fr79,fr40],[3,45000000060,134308407,35611128,4010949177,836263215,527534927,798202832,30000,1002254811,74325594,994987304,46837227,1751428678,2508268869,6241315432,3157820513]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr67,fr70,fr52,fr74,fr79,fr40,fr47],[6,90000000120,268616814,71222256,7798921572,3307689498,1005519458,1546855268,60000,2004509622,2423540573,93674454,3701058940,5016537738,16099809772,5076881126,74325594]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr67,fr70,fr52,fr74,fr79,fr40,fr65],[1,15000000020,44769469,11870376,1299820262,427405593,208878573,299101208,10000,334084937,414246428,15612409,451675170,836089623,2642009632,887438851,12387599]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr5,fr69,fr70,fr72,fr73,fr52,fr80,fr81,fr27],[18,270000000360,805850442,213666768,14473309467,2078525328,1624007430,180000,111868627,29507257992,281023362,8367914474,858785564,29665440036,17798494148,1670424685,334084937]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr91,fr92,fr97,fr67,fr93,fr98],[2,89538938,23740752,612004482,2174514522,170005166,350450436,20000,49550396,668169874,335839498,30000000040,32679152834,1558518762,642678871,31224818,2022629682]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr91,fr92,fr97,fr67,fr93,fr98],[2,89538938,23740752,612004482,2174514522,170005166,350450436,20000,49550396,668169874,335839498,30000000040,32679152834,1558518762,642678871,31224818,2022629682]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr91,fr92,fr97,fr99,fr100,fr101],[1,44769469,11870376,306002241,2098572102,85002583,175225218,10000,24775198,334084937,167919749,15000000020,15328261576,779259381,1011314841,12581486,15612409]⟩,⟨[fr86,fr1,fr2,fr117,fr118,fr3,fr13,fr5,fr6,fr119,fr97,fr102,fr120,fr121,fr122,fr123,fr124],[2,30000000040,3792613793,448496461,175225218,180445270,20000,49550396,668169874,836089623,2170523244,(-100651888),562818380,1366106570,89538938,23740752,31224818]⟩,⟨[fr86,fr1,fr87,fr88,fr18,fr42,fr43,fr13,fr5,fr6,fr97,fr121,fr140,fr144,fr74,fr148,fr149],[1,15000000020,44769469,11870376,9689120293,1792947175,1883169810,10000,24775198,334084937,3804521055,683053285,(-439567634),15612409,836089623,2719259433,5123833776]⟩,⟨[fr86,fr1,fr87,fr88,fr2,fr18,fr3,fr13,fr5,fr6,fr97,fr121,fr140,fr144,fr74,fr148,fr150],[2,30000000040,89538938,23740752,7352233970,546542486,180445270,20000,49550396,668169874,3842702490,1366106570,62449637,31224818,1672179246,1672179246,1051351308]⟩,⟨[fr86,fr1,fr87,fr34,fr2,fr42,fr43,fr13,fr5,fr97,fr121,fr154,fr15,fr155,fr157,fr74,fr46],[1,15000000020,44769469,1149397333,2266491851,85002583,175225218,10000,24775198,947179130,683053285,(-12581486),11870376,15612409,1011314841,836089623,334084937]⟩,⟨[fr86,fr45,fr46],[0,1,1]⟩,⟨[fr216,fr87,fr28,fr2,fr217,fr42,fr43,fr13,fr5,fr6,fr7,fr218,fr91,fr92,fr219,fr94,fr220],[1,44973642,1354195994,691898483,158317883,195980925,325044320,10000,24637703,379802191,140037785,338712866,313928098,1019056836,17440449,207083635,497030749]⟩,⟨[fr216,fr87,fr28,fr2,fr18,fr217,fr42,fr43,fr13,fr5,fr6,fr218,fr91,fr92,fr67,fr219,fr220],[12,539683704,16250351928,9296783244,1427851756,3950967908,2848771824,4397532564,120000,295652436,4557626292,3504403252,3767137176,10240679136,621250905,209285388,7455371160]⟩,⟨[fr216,fr1,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr92,fr102,fr14,fr225,fr223,fr226],[3,941784294,4062587982,1081633951,90912026,478102211,30000,73913109,1139406573,375959155,3004261594,4103509210,(-183014477),134920926,1553202325,52321347,1553202325]⟩,⟨[fr216,fr1,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr92,fr102,fr227,fr110,fr88,fr226],[3,941784294,4062587982,1081633951,90912026,478102211,30000,73913109,1139406573,375959155,3004261594,4103509210,(-183014477),1553202325,134920926,52321347,1553202325]⟩,⟨[fr216,fr1,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr92,fr102,fr229,fr110,fr228,fr226],[3,941784294,4062587982,1081633951,90912026,478102211,30000,73913109,1139406573,375959155,3004261594,4103509210,(-183014477),1553202325,134920926,52321347,1553202325]⟩,⟨[fr216,fr28,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr91,fr97,fr102,fr234,fr128,fr235,fr226,fr236],[3,6717360283,3736406252,90912026,478102211,30000,73913109,1139406573,349489293,941784294,2654772301,(-183014477),134920926,418594848,52321347,1553202325,1156674664]⟩,⟨[fr216,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr8,fr102,fr120,fr128,fr235,fr237,fr238,fr190],[3,2458314129,2583764748,90912026,478102211,30000,73913109,627392280,512014293,1604273853,(-183014477),1502130797,418594848,52321347,134920926,261606735,(-941784294)]⟩,⟨[fr216,fr2,fr3,fr43,fr13,fr5,fr6,fr7,fr8,fr102,fr235,fr237,fr238,fr192,fr193,fr52,fr75],[3,1172545977,387179640,10545,30000,73913109,1139406573,1434285543,4062587982,(-1139197809),52321347,134920926,261606735,(-104666750),313928098,4916628258,1434274998]⟩]
private theorem frk3:FQ.allOk 16 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr216,fr28,fr18,fr42,fr43,fr13,fr5,fr21,fr30,fr8,fr125,fr235,fr237,fr238,fr192,fr193,fr78],[6,7030432408,4227608300,364838529,1139218899,60000,147826218,395764970,2278813146,698978586,2376018395,104642694,269841852,523213470,(-209333500),627856196,7677098616]⟩,⟨[fr216,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr102,fr235,fr237,fr238,fr192,fr193,fr55,fr74,fr232],[3,956183332,4188038601,90912026,478102211,30000,73913109,1139406573,(-183014477),52321347,134920926,261606735,(-104666750),313928098,3004261594,2628302439,3106404650]⟩,⟨[fr216,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr8,fr91,fr102,fr120,fr235,fr237,fr238,fr195],[3,2458314129,2583764748,90912026,478102211,30000,73913109,627392280,512014293,1604273853,523189446,(-183014477),1502130797,52321347,134920926,261606735,418594848]⟩,⟨[fr216,fr18,fr19,fr217,fr42,fr43,fr92,fr133,fr239,fr135],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr216,fr18,fr19,fr217,fr42,fr43,fr92,fr133,fr239,fr136],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr216,fr1,fr28,fr18,fr42,fr13,fr5,fr6,fr30,fr218,fr92,fr240,fr133,fr239,fr138,fr14,fr241],[8,2511424784,7085337796,3512087630,6463953152,80000,197101624,1979446537,1058970991,1630288174,5132236420,3748230156,2041354450,(-5378518330),1114635812,359789136,139523592]⟩,⟨[fr216,fr1,fr87,fr28,fr18,fr217,fr42,fr13,fr5,fr6,fr218,fr92,fr240,fr239,fr140,fr242,fr142],[6,1883568588,269841852,5314003347,3163551218,1001530342,4847964864,60000,147826218,2278813146,1752201626,6911208990,2811172617,(-5564904585),835976859,104642694,3062031675]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr151,fr92,fr239,fr140,fr242,fr52,fr46,fr81],[4,1255712392,179894568,5416783976,3098927748,949590608,1465844188,40000,98550812,3504403252,2157847320,(-2485123720),353182461,69761796,692183832,1519208764,2485123720]⟩,⟨[fr216,fr28,fr92,fr239,fr140,fr56,fr82,fr146],[0,10,12,(-6),1,(-6),2,10]⟩,⟨[fr216,fr1,fr87,fr2,fr3,fr13,fr6,fr20,fr97,fr239,fr121,fr140,fr242,fr55,fr56,fr74,fr148],[4,1255712392,179894568,7907135576,516253580,40000,1519208764,98550812,3982004016,3095018588,9002437296,(-576841257),69761796,2573556568,2996467776,3504403252,9300237180]⟩,⟨[fr216,fr1,fr28,fr2,fr18,fr42,fr13,fr5,fr6,fr30,fr218,fr92,fr240,fr239,fr153,fr14,fr88],[4,1255712392,3950939788,1633083560,327095700,2415434796,40000,98550812,1295926436,223282328,1019279532,2157847320,1465844188,(-2485123720),353182461,179894568,69761796]⟩,⟨[fr216,fr18,fr217,fr42,fr43,fr92,fr239,fr154,fr243,fr244],[0,8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr216,fr18,fr19,fr217,fr42,fr43,fr92,fr239,fr154,fr245],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr216,fr18,fr19,fr42,fr43,fr92,fr239,fr154,fr243,fr81],[0,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr216,fr1,fr87,fr34,fr2,fr3,fr13,fr5,fr6,fr239,fr121,fr154,fr246,fr52,fr74,fr250,fr157],[4,1255712392,179894568,1912436964,6980206732,516253580,40000,98550812,1519208764,1912408844,6637217808,(-379739633),69761796,6555560584,3504403252,1912408844,7329220940]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr6,fr92,fr239,fr154,fr246,fr52,fr74,fr251],[4,1255712392,179894568,5416783976,3098927748,949590608,1465844188,40000,98550812,1519208764,2157847320,(-2485123720),353182461,69761796,692183832,3504403252,2485123720]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr18,fr42,fr43,fr13,fr6,fr20,fr92,fr239,fr154,fr246,fr74,fr252],[4,1255712392,179894568,31154978484,1444917364,18970350884,9094817452,9611071032,40000,1519208764,98550812,22827243576,(-12819821848),4228694259,69761796,3504403252,12918372660]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr42,fr43,fr13,fr5,fr151,fr92,fr239,fr154,fr246,fr52,fr46,fr81],[4,1255712392,179894568,5416783976,3098927748,949590608,1465844188,40000,98550812,3504403252,2157847320,(-2485123720),353182461,69761796,692183832,1519208764,2485123720]⟩,⟨[fr216,fr92,fr239,fr154,fr56,fr82,fr253],[0,12,(-6),1,(-6),2,10]⟩,⟨[fr216,fr1,fr87,fr28,fr2,fr3,fr13,fr5,fr6,fr239,fr121,fr154,fr246,fr55,fr56,fr74,fr254],[4,1255712392,179894568,5416783976,6980206732,516253580,40000,98550812,1519208764,1912408844,6637217808,(-379739633),69761796,6555560584,1912408844,3504403252,7329220940]⟩,⟨[fr216,fr1,fr28,fr19,fr3,fr13,fr20,fr96,fr218,fr255,fr239,fr163,fr121,fr164,fr14,fr256,fr27],[324,101712703752,232109417458,74867887676,41816539980,3240000,1146176334,31844444574,61215941486,171321711074,488077565260,90768033392,518672695944,(-101415657321),14571460008,5650705476,6836439438]⟩,⟨[fr216,fr28,fr18,fr19,fr217,fr92,fr255,fr257],[0,5,3,3,3,4,1,6]⟩,⟨[fr216,fr1,fr3,fr13,fr30,fr255,fr239,fr121,fr164,fr14,fr256,fr45,fr258,fr259,fr260,fr52,fr181],[28,8789986744,3613775060,280000,12265411382,8936141352,34040729328,52023694088,(-8767400999),1259261976,488332572,1630950034,3783026852,344927842,21415292776,42105897236,10639780592]⟩,⟨[fr216,fr1,fr28,fr217,fr3,fr13,fr30,fr239,fr121,fr164,fr14,fr256,fr45,fr259,fr52,fr183,fr261],[168,52739920464,227504926992,3790400972,21682650360,1680000,73592468292,66011666348,250144137736,(-12371688311),7555571856,2929995432,9785700204,6980206732,275333544528,293517774380,9821279360]⟩,⟨[fr216,fr1,fr28,fr2,fr217,fr3,fr13,fr30,fr239,fr121,fr14,fr256,fr45,fr258,fr52,fr183,fr262],[6,1883568588,3833872088,6179006222,3701128408,774380370,60000,2628302439,(-1555476470),1107647240,269841852,104642694,349489293,2145651938,7687688938,2278437798,147826218]⟩,⟨[fr216,fr1,fr28,fr2,fr3,fr13,fr6,fr239,fr163,fr121,fr164,fr14,fr256,fr259,fr55,fr56,fr74],[4,1255712392,5416783976,1810560620,516253580,40000,1519208764,783346024,3100079060,4379092168,(-872493693),179894568,69761796,49275406,(-5844755656),290591964,3504403252]⟩,⟨[fr216,fr28,fr255,fr239,fr121,fr164,fr180,fr52,fr181],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fr216,fr1,fr28,fr2,fr3,fr13,fr30,fr239,fr121,fr164,fr14,fr256,fr45,fr263,fr52,fr183,fr261],[80,25114247840,178423744560,136099731388,10325071600,800000,35044032520,(-17522016260),21203969880,15108763755,3597891360,1395235920,4659857240,1752201626,166155244200,160902290700,1533387012]⟩,⟨[fr216,fr1,fr28,fr2,fr217,fr3,fr13,fr30,fr92,fr239,fr164,fr14,fr256,fr45,fr52,fr183,fr262],[8,2511424784,10833567952,13960413464,3504403252,1032507160,80000,3504403252,1384006264,(-3504403252),1072825969,359789136,139523592,465985724,13111121168,7329220940,197101624]⟩,⟨[fr216,fr28,fr2,fr163,fr252,fr55,fr56],[0,2,1,1,1,(-3),1]⟩,⟨[fr216,fr1,fr28,fr18,fr3,fr13,fr30,fr97,fr255,fr239,fr121,fr164,fr14,fr256,fr45,fr264,fr265],[12,3767137176,6876637588,2712880512,1548760740,120000,5256604878,22379562264,12370493768,31033058088,21021341464,(-4095743259),539683704,209285388,698978586,7556685396,295652436]⟩,⟨[fr216,fr1,fr28,fr18,fr3,fr13,fr30,fr97,fr255,fr239,fr121,fr164,fr14,fr256,fr45,fr264,fr265],[12,3767137176,6876637588,2712880512,1548760740,120000,5256604878,22379562264,12370493768,31033058088,21021341464,(-4095743259),539683704,209285388,698978586,7556685396,295652436]⟩,⟨[fr216,fr1,fr87,fr28,fr18,fr3,fr13,fr6,fr20,fr30,fr218,fr255,fr239,fr163,fr121,fr186,fr266],[4,1255712392,179894568,4493180664,172999440,516253580,40000,1160002814,98550812,359205950,928663784,825052500,1645044528,1449974060,2802279176,576841257,69761796]⟩,⟨[fr216,fr1,fr87,fr28,fr18,fr3,fr13,fr6,fr20,fr30,fr218,fr255,fr239,fr163,fr121,fr222,fr188],[4,1255712392,179894568,4493180664,172999440,516253580,40000,1160002814,98550812,359205950,928663784,825052500,1645044528,1449974060,2802279176,69761796,576841257]⟩,⟨[fr216,fr87,fr28,fr2,fr42,fr13,fr5,fr6,fr30,fr218,fr255,fr240,fr239,fr163,fr189,fr190,fr267],[14,629630988,15312926226,10496799064,3509467332,140000,344927842,4781064301,536166373,3731026212,987640259,2658177431,(-3426282866),2145181527,(-5354719720),(-4394993372),244166286]⟩,⟨[fr216,fr87,fr28,fr2,fr42,fr13,fr5,fr6,fr30,fr218,fr255,fr240,fr239,fr163,fr192,fr193,fr267],[42,1888892964,45938778678,31490397192,10528401996,420000,1034783526,14343192903,1608499119,11193078636,2962920777,7974532293,(-10278848598),6435544581,(-11669165788),4394993372,732498858]⟩]
private theorem frk4:FQ.allOk 16 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr216,fr87,fr28,fr2,fr42,fr13,fr5,fr6,fr30,fr218,fr255,fr240,fr239,fr163,fr194,fr195,fr267],[14,629630988,15312926226,10496799064,3509467332,140000,344927842,4781064301,536166373,3731026212,987640259,2658177431,(-3426282866),2145181527,959726348,4394993372,244166286]⟩,⟨[fr268,fr1,fr16,fr17,fr34,fr18,fr19,fr117,fr217,fr3,fr4,fr20,fr9,fr10,fr25,fr26,fr27],[36,9929779164,1579422024,431164008,28000556044,63433657346,6475610782,4128246848,3569838908,4280640444,14585654556,222334138,11712592940,61737458244,5664583297,563631120,669500954]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr29,fr6,fr7,fr96,fr31,fr32,fr9,fr25,fr26,fr33],[6,1654963194,263237004,71860668,2679301100,713440074,2430942426,6122682198,819389406,3253113258,4773204696,49546394,6122640078,2047248930,1780285403,93938520,6122682198]⟩,⟨[fr268,fr1,fr16,fr17,fr34,fr2,fr117,fr3,fr4,fr29,fr6,fr30,fr9,fr10,fr25,fr26,fr35],[4,1103308796,175491336,47907112,293384116,1238750120,945303814,475626716,1620628284,495463940,85186524,1253815384,419528806,5072716012,331564549,62625680,49546394]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr217,fr3,fr4,fr6,fr30,fr8,fr9,fr10,fr25,fr26,fr40,fr41],[4,1103308796,175491336,47907112,1036614136,56160,475626716,1620628284,1177098156,161903752,202079824,1410400526,3586380352,331564549,62625680,743167830,49546394]⟩,⟨[fr268,fr34,fr18,fr19,fr42,fr43,fr39,fr24,fr25,fr44],[0,1,51,43,2,2,1,4,1,1]⟩,⟨[fr268,fr1,fr16,fr17,fr3,fr4,fr29,fr6,fr21,fr30,fr8,fr25,fr26,fr47,fr52,fr49,fr58],[1200,330992638800,52647400800,14372133600,142688014800,486188485200,524796455170,334874696575,693667704590,66825875825,870354762350,90740852020,18787704000,12245364396,2998068526800,1745702536,428647158470]⟩,⟨[fr268,fr1,fr16,fr17,fr3,fr4,fr29,fr30,fr32,fr25,fr26,fr45,fr52,fr49,fr53,fr59,fr60],[196,54062131004,8599075464,2347448488,23305709084,79410785916,133442208424,81993865310,242809778038,40115455621,3068658320,16382771818,246874748006,4814652578,391775840908,205661997094,9588411122]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr30,fr26,fr45,fr52,fr53,fr59,fr61,fr62],[2,551654398,87745668,23953556,2723296336,1927456851,237813358,810314142,1525554579,836672095,31312840,167171141,4996780878,1377764968,1525554579,49546394,327798782]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr29,fr30,fr26,fr45,fr47,fr52,fr49,fr59,fr63],[170,46890623830,7458381780,2036052260,222326023250,44274631465,20214135430,68876702070,144297705815,71117128075,2661591400,14209546985,1281055696,424726374630,549777366,50059910625,45370426010]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr3,fr4,fr29,fr6,fr30,fr8,fr32,fr25,fr26,fr47,fr52,fr54],[4,1103308796,175491336,47907112,3094405030,475626716,1620628284,3963711520,407112334,931889574,1482909232,621546440,331564549,62625680,49546394,9372015316,872851268]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr6,fr31,fr25,fr26,fr47,fr55,fr56,fr74,fr83,fr57],[300,82748159700,13161850200,3593033400,321729415072,35672003700,121547121300,89950927884,436425634,22685213005,4696926000,3061341099,749517131700,244907287920,256238736108,393187744905,653403844320]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr29,fr6,fr7,fr96,fr32,fr9,fr10,fr25,fr26,fr65],[4,1103308796,175491336,47907112,3963773710,475626716,1620628284,3468247580,1339001908,3685696562,2320863942,2725023590,2355760500,118076612,331564549,62625680,49546394]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr20,fr67,fr70,fr52,fr74,fr79,fr40],[1,275827199,43872834,11976778,1336874971,279955027,146922741,265829420,405157071,334750477,24773197,331499025,15656420,1435072759,836672095,2081137045,1052955121]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr67,fr70,fr52,fr74,fr79,fr40,fr38],[2,551654398,87745668,23953556,2599430351,1352652358,194752694,432566052,810314142,669500954,662998050,31312840,3266516670,1673344190,4955016394,2105910242,24773197]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr20,fr67,fr70,fr52,fr74,fr79,fr40],[1,275827199,43872834,11976778,1336874971,279955027,146922741,265829420,405157071,334750477,24773197,331499025,15656420,1435072759,836672095,2081137045,1052955121]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr67,fr70,fr52,fr74,fr79,fr40,fr47],[12,3309926388,526474008,143721336,15596582106,6629522328,1663980104,3090860252,4861884852,4017005724,4845050195,187877040,17617244260,10040065140,32207418064,10158141752,148639182]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr42,fr43,fr4,fr6,fr67,fr70,fr52,fr74,fr79,fr40,fr65],[6,1654963194,263237004,71860668,7798291053,2571565254,1079722022,1793162096,2430942426,2008502862,2484458090,93938520,7817694250,5020032570,15855977062,5326802846,74319591]⟩,⟨[fr268,fr1,fr16,fr17,fr28,fr2,fr3,fr4,fr5,fr69,fr70,fr52,fr72,fr73,fr80,fr81,fr27],[18,4964889582,789711012,215582004,14470826469,1542378576,2140320222,7292827278,111167069,29534724294,281815560,44971027902,8365088170,862587637,17822131354,1673752385,334750477]⟩,⟨[fr272,fr87,fr88,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr91,fr92,fr97,fr67,fr93,fr98],[12,526474008,143721336,10772417972,673052224,2099932372,4861884852,297278364,4017005724,4473626768,14513691908,3309926388,19416646004,7067263872,3854122315,187877040,12139997512]⟩,⟨[fr272,fr87,fr88,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr91,fr92,fr97,fr67,fr93,fr98],[12,526474008,143721336,10772417972,673052224,2099932372,4861884852,297278364,4017005724,4473626768,14513691908,3309926388,19416646004,7067263872,3854122315,187877040,12139997512]⟩,⟨[fr272,fr87,fr88,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr96,fr91,fr97,fr99,fr221,fr100,fr101],[12,526474008,143721336,30189063976,673052224,2099932372,4861884852,297278364,2615494862,1401510862,7237043416,3309926388,14343912364,4863349020,7276648492,149229001,187877040]⟩,⟨[fr272,fr1,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr119,fr102,fr120,fr121,fr122,fr123,fr124],[6,1654963194,3533631936,7247815995,336526112,1049966186,2430942426,148639182,173246388,1835256474,674759811,(-298458002),5395238945,4086637704,263237004,71860668,93938520]⟩,⟨[fr272,fr128,fr121],[0,1,1]⟩,⟨[fr272,fr1,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr121,fr140,fr144,fr52,fr74,fr148],[12,3309926388,526474008,143721336,19207261384,15845151612,673052224,2099932372,4861884852,297278364,4017005724,8173275408,(-149229001),187877040,21580955780,10040065140,12139997512]⟩,⟨[fr272,fr1,fr87,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr96,fr97,fr121,fr154,fr15,fr155,fr157],[12,3309926388,526474008,35052412996,673052224,2099932372,4861884852,297278364,183820352,3833185372,2373694396,19207261384,8173275408,(-149229001),143721336,187877040,12139997512]⟩,⟨[fr272,fr45,fr46],[0,1,1]⟩]
private theorem frk5:FQ.allOk 16 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr0,fr1,fr16,fr17,fr18,fr19,fr3,fr4,fr20,fr21,fr22,fr23,fr9,fr10,fr24,fr25,fr26,fr27],[18,270000000360,805850442,213666768,14392980137,2731825633,1624007430,180000,111868627,2066058044,1782293312,1782293312,5854381922,14808915348,16040766168,2838870076,281023362,334084937]⟩,⟨[fr0,fr1,fr16,fr17,fr28,fr2,fr18,fr3,fr4,fr6,fr36,fr7,fr37,fr9,fr10,fr25,fr26,fr38],[1,15000000020,44769469,11870376,185806965,213306968,579946592,90222635,10000,334084937,371627970,836089623,371627970,836089623,277923674,83558404,15612409,12387599]⟩,⟨[fr0,fr1,fr16,fr17,fr76,fr43,fr4,fr5,fr6,fr37,fr32,fr70,fr72,fr52,fr74,fr33,fr77,fr78],[1,15000000020,44769469,11870376,2662035826,90222635,10000,24775198,334084937,1754758720,1087715356,15612409,274042901,199474106,836089623,1754758720,1754758720,4161786797]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr89,fr42,fr43,fr13,fr5,fr6,fr7,fr90,fr91,fr92,fr93,fr94,fr95],[1,44769469,11870376,1085261622,602906656,85001586,232456971,322679606,10000,24775198,334084937,235995111,357361578,15000000020,15749758865,15612409,274042901,442363164]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr18,fr89,fr42,fr43,fr13,fr5,fr6,fr90,fr91,fr92,fr67,fr93,fr95],[20,895389380,237407520,21705232440,14250476328,2811385676,6561847272,5745311024,7549763724,200000,495503960,6681698740,5573930820,300000000400,310610490884,1370214505,312248180,12135778092]⟩,⟨[fr86,fr1,fr34,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr92,fr97,fr102,fr14,fr103,fr107,fr105,fr108],[2,30000000040,612004482,2174514522,170005166,350450436,20000,49550396,668169874,335839498,2679152794,1558518762,(-100651888),89538938,23740752,1011314841,31224818,1011314841]⟩,⟨[fr86,fr1,fr34,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr92,fr97,fr102,fr112,fr110,fr15,fr111,fr108],[2,30000000040,612004482,2174514522,170005166,350450436,20000,49550396,668169874,335839498,2679152794,1558518762,(-100651888),1011314841,89538938,23740752,31224818,1011314841]⟩,⟨[fr86,fr1,fr34,fr2,fr42,fr43,fr13,fr5,fr30,fr96,fr92,fr97,fr102,fr116,fr110,fr114,fr115,fr108],[2,30000000040,612004482,2174514522,170005166,350450436,20000,49550396,668169874,335839498,2679152794,1558518762,(-100651888),1011314841,89538938,23740752,31224818,1011314841]⟩,⟨[fr86,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr69,fr119,fr91,fr97,fr120,fr130,fr131,fr128,fr132,fr108],[2,1269674318,2315555017,69353278,249798548,20000,49550396,668169874,301955664,685111791,30000000040,900848926,698058443,89538938,23740752,29711508590,31224818,269403780]⟩,⟨[fr86,fr18,fr19,fr89,fr42,fr43,fr92,fr133,fr134,fr135],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr86,fr18,fr19,fr89,fr42,fr43,fr92,fr133,fr134,fr136],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr86,fr1,fr88,fr18,fr42,fr43,fr13,fr5,fr30,fr90,fr92,fr97,fr137,fr133,fr134,fr138,fr14,fr139],[6,90000000120,71222256,25503608562,10421843552,757820626,60000,148651188,2004509622,335839498,6778718022,11614249100,5102679368,8988927192,(-5438518866),2329085427,268616814,93674454]⟩,⟨[fr86,fr28,fr18,fr19,fr89,fr42,fr43,fr92,fr134,fr140,fr141],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr86,fr18,fr89,fr42,fr43,fr92,fr97,fr134,fr140,fr142,fr143],[0,14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr86,fr1,fr87,fr88,fr2,fr42,fr13,fr5,fr6,fr137,fr134,fr121,fr140,fr144,fr145,fr74,fr146,fr52],[2,30000000040,89538938,23740752,1587274134,870906038,20000,49550396,668169874,525675654,(-525675654),314755262,62449637,31224818,3842702490,1672179246,2696198898,1193457388]⟩,⟨[fr86,fr28,fr92,fr134,fr140,fr146,fr147,fr82],[0,10,12,(-6),1,10,(-6),2]⟩,⟨[fr86,fr1,fr87,fr88,fr18,fr42,fr43,fr13,fr5,fr151,fr92,fr97,fr134,fr140,fr144,fr46,fr152,fr149],[2,30000000040,89538938,23740752,6688363232,1773054728,1953499998,20000,49550396,1672179246,2259572674,2170523244,(-1812839622),27284543,31224818,668169874,1812839622,2996309064]⟩,⟨[fr86,fr1,fr87,fr88,fr34,fr2,fr3,fr13,fr5,fr96,fr92,fr134,fr140,fr144,fr80,fr46,fr152,fr150],[8,120000000160,358155752,94963008,8682092976,14038125920,721781080,80000,198201584,13184640016,1224290704,(-3344358492),1085888171,124899272,6495923032,2672679496,3344358492,7549763724]⟩,⟨[fr86,fr1,fr34,fr2,fr18,fr42,fr13,fr5,fr6,fr30,fr90,fr92,fr137,fr134,fr153,fr14,fr103,fr111],[10,150000000200,14627498082,3350356302,911734612,6647537374,100000,247751980,2599912031,740937339,2293007184,5305245242,3774881862,(-6067889046),885499981,447694690,118703760,156124090]⟩,⟨[fr86,fr1,fr87,fr18,fr89,fr42,fr13,fr5,fr6,fr90,fr92,fr97,fr137,fr134,fr154,fr15,fr155,fr156],[1,15000000020,44769469,1603319092,400050537,1114200097,10000,24775198,334084937,278696541,1878863603,563857089,602211366,(-1280958444),200911588,11870376,15612409,1123615899]⟩,⟨[fr86,fr1,fr87,fr34,fr2,fr3,fr13,fr5,fr6,fr97,fr134,fr121,fr154,fr15,fr155,fr157,fr74,fr158],[1,15000000020,44769469,1324622551,3402845742,90222635,10000,24775198,334084937,1648080002,525675654,1734404593,(-100194095),11870376,15612409,1887440931,836089623,525675654]⟩,⟨[fr86,fr1,fr87,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr92,fr97,fr134,fr154,fr15,fr155,fr74,fr159],[10,150000000200,447694690,9471343648,8506510736,2872655512,3774881862,100000,247751980,3340849370,5305245242,1381272572,(-6067889046),885499981,118703760,156124090,8360896230,6067889046]⟩,⟨[fr86,fr1,fr87,fr28,fr2,fr18,fr42,fr43,fr13,fr6,fr160,fr92,fr134,fr154,fr15,fr155,fr74,fr161],[1,15000000020,44769469,5205604206,278754405,4679224629,2281058651,2371281286,10000,334084937,24775198,5583037345,(-3133045315),1035896152,11870376,15612409,836089623,3157820513]⟩,⟨[fr86,fr1,fr87,fr34,fr2,fr42,fr43,fr13,fr5,fr151,fr96,fr92,fr134,fr154,fr15,fr155,fr46,fr152],[10,150000000200,447694690,10852616220,7125238164,2872655512,3774881862,100000,247751980,6979623658,1381272572,5305245242,(-6067889046),885499981,118703760,156124090,3340849370,6067889046]⟩,⟨[fr86,fr1,fr88,fr34,fr2,fr3,fr13,fr160,fr90,fr97,fr162,fr134,fr163,fr121,fr164,fr14,fr165,fr166],[54,810000001080,641000304,60104785046,18579987129,4872022290,540000,335605881,11708763844,33137347936,29291125458,81511492466,11037552082,82743360490,(-16104241002),2417551326,843070086,1002254811]⟩,⟨[fr86,fr18,fr19,fr89,fr92,fr162,fr134,fr167,fr168],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr86,fr1,fr88,fr3,fr13,fr6,fr7,fr90,fr134,fr163,fr121,fr164,fr14,fr165,fr169,fr170,fr171,fr172],[7,105000000140,83092632,631558445,70000,2338594559,1228214757,2360280706,2133900508,1387307506,9049174011,(-1568490595),313386283,109286863,3627049284,86713193,14850929922,16488473789]⟩,⟨[fr86,fr1,fr88,fr34,fr2,fr3,fr13,fr30,fr97,fr134,fr121,fr164,fr14,fr165,fr45,fr170,fr173,fr158],[2,30000000040,23740752,3640253022,5765133168,180445270,20000,836089623,3296160004,2042359228,5450825026,(-448140170),89538938,31224818,167919749,24775198,4765889782,1794607248]⟩,⟨[fr86,fr1,fr88,fr3,fr13,fr30,fr97,fr134,fr121,fr164,fr14,fr165,fr45,fr167,fr173,fr176,fr177,fr52],[62,930000001240,735963312,5593803370,620000,25918778313,45601437490,108198869899,258747043468,(-42973203740),2775707078,967969358,5205512219,71437700049,49752916975,3676116985,5816171694,56579522634]⟩,⟨[fr86,fr159,fr147],[0,1,1]⟩,⟨[fr86,fr1,fr88,fr2,fr3,fr13,fr30,fr97,fr134,fr121,fr164,fr14,fr165,fr45,fr167,fr173,fr159,fr178],[4,60000000080,47481504,13611382968,360890540,40000,1672179246,6592320008,778080065,4288373270,(-400776380),179077876,62449636,335839498,1324622551,3575896071,546542486,99100792]⟩,⟨[fr86,fr1,fr88,fr2,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr167,fr173,fr161,fr179,fr52],[6,90000000120,71222256,14101316552,541335810,60000,2508268869,3435166812,10968653334,(-1344420510),268616814,93674454,503759247,6039109402,6221936730,1860686650,74325594,13235678542]⟩,⟨[fr86,fr159,fr147],[0,1,1]⟩,⟨[fr86,fr28,fr162,fr134,fr121,fr164,fr180,fr52,fr181],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fr86,fr1,fr88,fr2,fr89,fr3,fr13,fr30,fr92,fr134,fr164,fr14,fr165,fr45,fr161,fr182,fr52,fr183],[2,30000000040,23740752,4639496408,45706832,180445270,20000,836089623,400326378,(-883216474),554569161,89538938,31224818,167919749,589757662,24775198,4381421626,4010837324]⟩,⟨[fr86,fr28,fr2,fr163,fr161,fr55,fr147],[0,2,1,1,1,(-3),1]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr86,fr1,fr88,fr34,fr18,fr3,fr13,fr30,fr97,fr162,fr134,fr121,fr164,fr14,fr165,fr45,fr184,fr185],[6,90000000120,71222256,11134615282,1094521476,541335810,60000,2508268869,10983001488,6129973660,15603151062,10784727194,(-2087676450),268616814,93674454,503759247,3530025858,148651188]⟩,⟨[fr86,fr1,fr88,fr34,fr18,fr3,fr13,fr30,fr97,fr162,fr134,fr121,fr164,fr14,fr165,fr45,fr184,fr185],[6,90000000120,71222256,11134615282,1094521476,541335810,60000,2508268869,10983001488,6129973660,15603151062,10784727194,(-2087676450),268616814,93674454,503759247,3530025858,148651188]⟩,⟨[fr86,fr1,fr87,fr88,fr34,fr3,fr13,fr6,fr160,fr30,fr90,fr97,fr162,fr134,fr163,fr121,fr186,fr187],[6,90000000120,268616814,71222256,7814738750,541335810,60000,1460558457,148651188,543951165,1309545136,178354516,1332872346,2837723090,2100145090,4442276506,898466946,93674454]⟩,⟨[fr86,fr1,fr87,fr88,fr34,fr3,fr13,fr6,fr160,fr30,fr90,fr97,fr162,fr134,fr163,fr121,fr101,fr188],[6,90000000120,268616814,71222256,7814738750,541335810,60000,1460558457,148651188,543951165,1309545136,178354516,1332872346,2837723090,2100145090,4442276506,93674454,898466946]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr18,fr42,fr13,fr5,fr6,fr30,fr90,fr137,fr134,fr163,fr189,fr190,fr191],[3,134308407,35611128,3856949436,2244806864,1513220357,931661235,30000,74325594,514323615,487931196,510802159,601164570,(-1111966729),885499981,(-45174773663),(-45000000060),46837227]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr18,fr42,fr13,fr5,fr6,fr30,fr90,fr137,fr134,fr163,fr192,fr193,fr191],[3,134308407,35611128,3856949436,2244806864,1513220357,931661235,30000,74325594,514323615,487931196,510802159,601164570,(-1111966729),885499981,(-30174773643),15000000020,46837227]⟩,⟨[fr86,fr87,fr88,fr34,fr2,fr42,fr13,fr5,fr6,fr30,fr90,fr162,fr137,fr134,fr163,fr194,fr195,fr191],[42,1880317698,498555792,57023732818,28400855382,13043257290,420000,1040558316,11740191681,2291375673,10177670940,3026440714,8416303980,(-9514652778),6344118306,2446830442,630000000840,655721178]⟩,⟨[fr216,fr1,fr28,fr2,fr217,fr42,fr43,fr13,fr5,fr6,fr30,fr218,fr92,fr102,fr14,fr107,fr223,fr224],[2,627856196,2708391988,1549463874,896469944,474795304,732922094,20000,49275406,402641443,356962939,346091916,1078923660,706364922,89947284,310640465,34880898,310640465]⟩,⟨[fr216,fr1,fr28,fr2,fr217,fr42,fr43,fr13,fr5,fr6,fr30,fr218,fr92,fr102,fr112,fr110,fr88,fr224],[2,627856196,2708391988,1549463874,896469944,474795304,732922094,20000,49275406,402641443,356962939,346091916,1078923660,706364922,310640465,89947284,34880898,310640465]⟩,⟨[fr216,fr1,fr28,fr2,fr217,fr42,fr43,fr13,fr5,fr6,fr30,fr218,fr92,fr102,fr116,fr110,fr228,fr224],[2,627856196,2708391988,1549463874,896469944,474795304,732922094,20000,49275406,402641443,356962939,346091916,1078923660,706364922,310640465,89947284,34880898,310640465]⟩,⟨[fr216,fr28,fr2,fr217,fr42,fr43,fr13,fr5,fr6,fr7,fr218,fr8,fr91,fr125,fr130,fr128,fr233,fr224],[6,7199402144,4278082094,1393326484,364838529,1139218899,60000,147826218,2278813146,1005853354,1778894804,925773820,1883568588,874392619,269841852,4009410984,104642694,793055322]⟩,⟨[fr268,fr1,fr16,fr17,fr2,fr3,fr4,fr6,fr36,fr7,fr96,fr37,fr32,fr9,fr10,fr25,fr26,fr38],[4,1103308796,175491336,47907112,1486454010,475626716,1620628284,1339001908,1486391820,3685696562,339008182,1486391820,743167830,3346688380,1109004492,331564549,62625680,49546394]⟩,⟨[fr268,fr1,fr16,fr17,fr76,fr43,fr4,fr5,fr6,fr37,fr32,fr70,fr52,fr72,fr74,fr33,fr77,fr78],[1,275827199,43872834,11976778,2577299546,118906679,405157071,24773197,334750477,1726498695,1088607189,15656420,934156534,273040979,836672095,1726498695,1726498695,4135535185]⟩,⟨[fr272,fr87,fr88,fr2,fr19,fr42,fr43,fr13,fr5,fr6,fr7,fr90,fr91,fr92,fr97,fr93,fr94,fr95],[5,219364170,59883890,6842751715,876993266,1019063907,1613597302,2025785355,123865985,1673752385,2464268848,2215876441,1379135995,5135767247,2944693280,78282100,1365204895,2215876441]⟩,⟨[fr272,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr90,fr91,fr92,fr97,fr67,fr93,fr95],[20,877456680,239535560,4137174348,21910187280,5168419544,7546553124,8103141420,495463940,6695009540,19686550636,12139997512,5516543980,16174413324,7641598772,1365204895,313128400,12139997512]⟩,⟨[fr272,fr1,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr92,fr97,fr102,fr14,fr103,fr107,fr105,fr108],[3,827481597,2693104493,168263056,524983093,1215471213,74319591,1004251431,1118406692,3628422977,4026679904,1766815968,(-149229001),131618502,35930334,1517499689,46969260,1517499689]⟩,⟨[fr272,fr1,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr92,fr97,fr102,fr112,fr110,fr15,fr111,fr108],[3,827481597,2693104493,168263056,524983093,1215471213,74319591,1004251431,1118406692,3628422977,4026679904,1766815968,(-149229001),1517499689,131618502,35930334,46969260,1517499689]⟩,⟨[fr272,fr1,fr2,fr42,fr43,fr13,fr5,fr6,fr7,fr96,fr92,fr97,fr102,fr116,fr110,fr114,fr115,fr108],[3,827481597,2693104493,168263056,524983093,1215471213,74319591,1004251431,1118406692,3628422977,4026679904,1766815968,(-149229001),1517499689,131618502,35930334,46969260,1517499689]⟩,⟨[fr272,fr2,fr19,fr42,fr43,fr13,fr5,fr30,fr96,fr91,fr97,fr102,fr130,fr131,fr128,fr132,fr108,fr273],[3,5820014047,3126909554,168263056,524983093,1215471213,74319591,1004251431,501513423,827481597,1766815968,(-149229001),131618502,35930334,393743289,46969260,1517499689,1115104553]⟩,⟨[fr272,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr119,fr102,fr120,fr131,fr128,fr132,fr237,fr274,fr190],[6,3533631936,7247815995,336526112,1049966186,2430942426,148639182,173246388,1835256474,674759811,(-298458002),5395238945,71860668,787486578,93938520,263237004,541553268,(-1654963194)]⟩,⟨[fr272,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr30,fr119,fr102,fr120,fr131,fr132,fr237,fr274,fr192,fr193],[6,3533631936,7247815995,336526112,1049966186,2430942426,148639182,173246388,1835256474,674759811,(-298458002),5395238945,71860668,93938520,263237004,541553268,(-235832180),551654398]⟩,⟨[fr272,fr34,fr2,fr43,fr13,fr5,fr6,fr30,fr69,fr91,fr97,fr102,fr120,fr131,fr132,fr108,fr237,fr195],[2,232593938,3225106464,237813358,810314142,49546394,1091915,668409039,336526112,289158872,945283374,12689370,1550122036,23953556,31312840,180517756,87745668,262495526]⟩,⟨[fr272,fr18,fr19,fr89,fr42,fr43,fr92,fr133,fr134,fr135],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr272,fr18,fr19,fr89,fr42,fr43,fr92,fr133,fr134,fr136],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr272,fr1,fr88,fr18,fr42,fr43,fr13,fr5,fr30,fr90,fr92,fr97,fr137,fr133,fr134,fr138,fr14,fr139],[12,3309926388,143721336,25924930074,17530574158,517354094,4861884852,297278364,4017005724,668684564,11604193932,16287313978,9220050106,13023680814,(-9888734670),3669506913,526474008,187877040]⟩,⟨[fr272,fr28,fr18,fr19,fr89,fr42,fr43,fr92,fr134,fr140,fr141],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr272,fr18,fr89,fr42,fr43,fr92,fr97,fr134,fr140,fr142,fr143],[0,14,6,2,2,12,6,(-6),1,16,6]⟩,⟨[fr272,fr1,fr87,fr88,fr2,fr42,fr13,fr5,fr6,fr137,fr134,fr121,fr140,fr144,fr145,fr52,fr74,fr146],[2,551654398,87745668,23953556,1590892416,812152828,810314142,49546394,669500954,524983093,(-524983093),312246382,62625682,31312840,2851221502,2896848506,1673344190,1702860405]⟩,⟨[fr272,fr1,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr151,fr92,fr134,fr140,fr144,fr52,fr46,fr152],[20,5516543980,877456680,239535560,11778773120,14268588508,5168419544,7546553124,8103141420,495463940,16733441900,10657869344,(-12139997512),1774617917,313128400,19781596284,6695009540,12139997512]⟩,⟨[fr272,fr28,fr92,fr134,fr140,fr147,fr82,fr146],[0,10,12,(-6),1,(-6),2,10]⟩,⟨[fr272,fr1,fr87,fr88,fr2,fr3,fr13,fr6,fr160,fr97,fr134,fr121,fr140,fr144,fr55,fr147,fr74,fr148],[4,1103308796,175491336,47907112,15817402728,475626716,1620628284,1339001908,99092788,11983256296,3289045828,9302516792,(-597917305),62625680,(-1989694540),3189953040,3346688380,9528408884]⟩,⟨[fr272,fr1,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr90,fr92,fr97,fr137,fr134,fr153,fr14,fr103,fr111],[60,16549631940,12411523044,65730561840,35191809268,2953108736,24309424260,1486391820,20085028620,16733441900,31973608032,42611346952,19686550636,(-36419992536),5323853751,2632370040,718606680,939385200]⟩,⟨[fr272,fr1,fr87,fr18,fr42,fr13,fr5,fr6,fr7,fr90,fr92,fr97,fr137,fr134,fr154,fr15,fr155,fr156],[16,4413235184,701965344,8519211804,15381450460,6482513136,396371152,5356007632,13265929988,8884227836,24154712452,5041316344,8641978662,(-17526206498),2722062415,191628448,250502720,13023680814]⟩,⟨[fr272,fr1,fr88,fr2,fr3,fr13,fr160,fr96,fr90,fr97,fr162,fr134,fr163,fr121,fr164,fr14,fr165,fr166],[972,268104037428,11641428216,907062099138,115577291988,393812673012,6003021726,75327234420,185717594780,1171235534516,502401510368,1417872586840,249038785748,1488174440256,(-289906111179),42644394648,15218040240,18076525758]⟩,⟨[fr272,fr18,fr19,fr89,fr92,fr162,fr134,fr167,fr168],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr272,fr1,fr88,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr169,fr170,fr171,fr172,fr52,fr181],[4,1103308796,47907112,475626716,1620628284,1673344190,2908001096,8540427328,(-1204883199),175491336,62625680,334342282,2412537156,49546394,7180828936,11949126592,7581024600,1238750120]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr272,fr1,fr88,fr28,fr89,fr3,fr13,fr30,fr121,fr164,fr14,fr165,fr45,fr170,fr171,fr52,fr261,fr183],[14,3861580786,167674892,3061525686,5755019050,1664693506,5672198994,5856704665,9535487976,438379774,614219676,219189880,1170197987,575501905,11306666870,34977466146,804179052,30369839502]⟩,⟨[fr272,fr1,fr88,fr89,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr169,fr171,fr172,fr52,fr262],[4,1103308796,47907112,4806090488,475626716,1620628284,1673344190,(-1353079058),18267020,(-399731729),175491336,62625680,334342282,3453011430,9261777484,6449296318,6540550326,99092788]⟩,⟨[fr272,fr28,fr19,fr92,fr134,fr163,fr171,fr55,fr147],[0,3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr272,fr1,fr88,fr34,fr2,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr170,fr173,fr52,fr158],[4,1103308796,47907112,11884163508,4825074312,475626716,1620628284,1673344190,4081788132,10888001400,(-895195669),175491336,62625680,334342282,49546394,9528408884,9993561756,3586324192]⟩,⟨[fr272,fr1,fr88,fr2,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr167,fr173,fr52,fr159,fr176],[4,1103308796,47907112,4825074312,475626716,1620628284,1673344190,1110747255,4945919646,(-895195669),175491336,62625680,334342282,2971040877,615286253,9993561756,2355757562,49546394]⟩,⟨[fr272,fr1,fr88,fr2,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr167,fr173,fr52,fr161,fr179],[12,3309926388,143721336,23898253184,1426880148,4861884852,5020032570,6865878108,21905031624,(-2685587007),526474008,187877040,1003026846,10091001412,12446767788,34692200392,1738731484,148639182]⟩,⟨[fr272,fr1,fr88,fr2,fr3,fr13,fr6,fr97,fr134,fr121,fr164,fr14,fr165,fr170,fr173,fr55,fr147,fr74],[4,1103308796,47907112,16709237820,475626716,1620628284,1339001908,11884163508,4081788132,10888001400,(-895195669),175491336,62625680,49546394,9528408884,(-1890601752),3586324192,3346688380]⟩,⟨[fr272,fr28,fr162,fr134,fr121,fr164,fr180,fr52,fr181],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fr272,fr28,fr134,fr121,fr164,fr161,fr182,fr52,fr183,fr261,fr275],[0,336,76,152,23,8,8,168,412,16,164]⟩,⟨[fr272,fr1,fr88,fr2,fr3,fr13,fr30,fr134,fr121,fr164,fr14,fr165,fr45,fr161,fr182,fr52,fr183,fr276],[8,2206617592,95814224,14361657872,951253432,3241256568,3346688380,(-2542709932),363430408,1475118867,350982672,125251360,668684564,373898864,99092788,22342878136,13062040820,1177883188]⟩,⟨[fr272,fr1,fr88,fr2,fr89,fr3,fr13,fr30,fr92,fr134,fr164,fr14,fr165,fr45,fr161,fr52,fr183,fr262],[8,2206617592,95814224,18523554968,2168811068,951253432,3241256568,3346688380,3600281112,(-4524565692),1970582807,350982672,125251360,668684564,2355754624,22342878136,11080185060,198185576]⟩,⟨[fr272,fr28,fr2,fr163,fr161,fr55,fr147],[0,2,1,1,1,(-3),1]⟩,⟨[fr272,fr1,fr88,fr34,fr2,fr3,fr13,fr30,fr97,fr162,fr134,fr121,fr164,fr14,fr165,fr45,fr184,fr185],[12,3309926388,143721336,8306551376,7671238068,1426880148,4861884852,5020032570,29980685268,12261556712,31203780456,21534609472,(-4171978827),526474008,187877040,1003026846,7067281500,297278364]⟩,⟨[fr272,fr1,fr88,fr34,fr2,fr3,fr13,fr30,fr97,fr162,fr134,fr121,fr164,fr14,fr165,fr45,fr184,fr185],[12,3309926388,143721336,8306551376,7671238068,1426880148,4861884852,5020032570,29980685268,12261556712,31203780456,21534609472,(-4171978827),526474008,187877040,1003026846,7067281500,297278364]⟩,⟨[fr272,fr1,fr87,fr88,fr34,fr2,fr3,fr13,fr6,fr160,fr30,fr90,fr162,fr134,fr163,fr121,fr186,fr187],[12,3309926388,526474008,143721336,8520470812,818101836,1426880148,4861884852,668690664,297278364,3348315060,1114478340,1155928576,2650585752,7216551732,8850732608,1793751915,187877040]⟩,⟨[fr272,fr1,fr87,fr88,fr34,fr2,fr3,fr13,fr6,fr160,fr30,fr90,fr162,fr134,fr163,fr121,fr101,fr188],[12,3309926388,526474008,143721336,8520470812,818101836,1426880148,4861884852,668690664,297278364,3348315060,1114478340,1155928576,2650585752,7216551732,8850732608,187877040,1793751915]⟩,⟨[fr272,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr90,fr97,fr137,fr134,fr163,fr189,fr190,fr191],[6,263237004,71860668,2660846638,6573056184,1034715843,650234457,2430942426,148639182,2008502862,1673344190,1421746028,548960730,(-2222304920),1774617917,(-2012935330),(-1654963194),93938520]⟩,⟨[fr272,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr90,fr97,fr137,fr134,fr163,fr192,fr193,fr191],[6,263237004,71860668,2660846638,6573056184,1034715843,650234457,2430942426,148639182,2008502862,1673344190,1421746028,548960730,(-2222304920),1774617917,(-1461280932),551654398,93938520]⟩,⟨[fr272,fr87,fr88,fr34,fr2,fr42,fr43,fr13,fr5,fr6,fr90,fr97,fr137,fr134,fr163,fr194,fr195,fr191],[6,263237004,71860668,2660846638,6573056184,1034715843,650234457,2430942426,148639182,2008502862,1673344190,1421746028,548960730,(-2222304920),1774617917,357972136,1654963194,93938520]⟩]
private theorem frk8:FQ.allOk 17 frc8=true:=by decide +kernel
private noncomputable def frc9:List FQ.C:=[⟨[fr86,fr1,fr34,fr2,fr89,fr42,fr43,fr13,fr5,fr7,fr30,fr90,fr92,fr102,fr14,fr103,fr104,fr105,fr106],[20,300000000400,21705232440,14250476328,9373232948,5745311024,7549763724,200000,495503960,4929240452,6681698740,2762545144,10610490484,7083999848,895389380,237407520,3033944523,312248180,3033944523]⟩,⟨[fr86,fr1,fr34,fr2,fr89,fr42,fr43,fr13,fr5,fr7,fr30,fr90,fr92,fr102,fr109,fr110,fr15,fr111,fr106],[20,300000000400,21705232440,14250476328,9373232948,5745311024,7549763724,200000,495503960,4929240452,6681698740,2762545144,10610490484,7083999848,3033944523,895389380,237407520,312248180,3033944523]⟩,⟨[fr86,fr1,fr34,fr2,fr89,fr42,fr43,fr13,fr5,fr7,fr30,fr90,fr92,fr102,fr113,fr110,fr114,fr115,fr106],[20,300000000400,21705232440,14250476328,9373232948,5745311024,7549763724,200000,495503960,4929240452,6681698740,2762545144,10610490484,7083999848,3033944523,895389380,237407520,312248180,3033944523]⟩,⟨[fr86,fr34,fr2,fr117,fr118,fr3,fr13,fr5,fr6,fr7,fr90,fr91,fr97,fr125,fr126,fr127,fr128,fr129,fr106],[1,593747372,1181796776,13108146,100194095,90222635,10000,24775198,334084937,780333057,538807560,15000000020,491514250,154439548,44769469,11870376,15394561855,15612409,134701890]⟩,⟨[fr86,fr174,fr159,fr175],[0,1,1,1]⟩,⟨[fr272,fr1,fr2,fr89,fr42,fr43,fr13,fr5,fr6,fr7,fr90,fr92,fr97,fr102,fr14,fr103,fr104,fr105,fr106],[10,2758271990,13023680814,2068587174,2584209772,3773276562,4051570710,247731970,3347504770,3637513796,4001411582,5328934672,5889386560,3549235834,438728340,119767780,1517499689,156564200,1517499689]⟩,⟨[fr272,fr1,fr2,fr89,fr42,fr43,fr13,fr5,fr6,fr7,fr90,fr92,fr97,fr102,fr109,fr110,fr15,fr111,fr106],[10,2758271990,13023680814,2068587174,2584209772,3773276562,4051570710,247731970,3347504770,3637513796,4001411582,5328934672,5889386560,3549235834,1517499689,438728340,119767780,156564200,1517499689]⟩,⟨[fr272,fr1,fr2,fr89,fr42,fr43,fr13,fr5,fr6,fr7,fr90,fr92,fr97,fr102,fr113,fr110,fr114,fr115,fr106],[10,2758271990,13023680814,2068587174,2584209772,3773276562,4051570710,247731970,3347504770,3637513796,4001411582,5328934672,5889386560,3549235834,1517499689,438728340,119767780,156564200,1517499689]⟩,⟨[fr272,fr34,fr2,fr89,fr42,fr43,fr13,fr5,fr6,fr90,fr91,fr97,fr125,fr120,fr126,fr127,fr128,fr129,fr106],[6,118173572,8118873082,1545816898,485755113,1199195187,2430942426,148639182,2008502862,1673344190,1654963194,3415458364,923824695,704730276,263237004,71860668,4006647666,93938520,804790272]⟩]
private theorem frk9:FQ.allOk 18 frc9=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalF128At256x65_0:Rules53 .f 256 ⟨1844988375,1754765740,-1648080002,400776380,960988897,-1361758257,-124899274,0,15000000020,2447019879,24775198,334084937,-683053285,10000,44769469,11870376,15612409⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 0 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,x0,y0,trivial⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.pay.floor,re,yn,ya,ezr,erz,hz.hw,t0,y0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,t0,y0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.oddLimit,un,ay,ezr,erz,t0,y0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,az,t0,y0,d0x2,d0x3,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 3 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 1 ⟨ζ,d0x0,d1x0,trivial⟩
    ·rcases step53 k (71) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,t0,y0,d0x3,d2x0,trivial⟩
     ·rcases step53 p (974) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases step53 w (-7) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,re,ut,ez,y0,d0x0,d0x3,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,y0,d0x0,d0x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 7 ⟨ζ,h.q.he.1,h.q.hv.2,t0,d0x3,d1x0,d3x0,d4x0,d4x1,vr,trivial⟩
      ·rcases step53 w (-7) with d4x0|d4x0
       ·rcases step53 a (2) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,y0,d0x3,d1x0,d2x0,d5x0,trivial⟩
        ·rcases step53 p (975) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,y0,d1x0,d2x0,d4x0,d5x0,d6x0,trivial⟩
         ·rcases step53 k (72) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,y0,d4x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,y0,d0x3,d1x0,d5x0,d7x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,y0,d0x3,d2x0,d3x0,d4x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,t0,y0,d0x3,trivial⟩
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases splitGap53 h.q.hp (by decide) (31) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 2 ⟨ζ,h.q.hv.1,ez,kwz,tf,d0x0,trivial⟩
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,y0,d1x0,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,d0x0,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kwz,y0,d0x0,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,y0,d0x0,d2x0,d3x0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kwz,y0,d0x0,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,tf,y0,d3x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,tf,y0,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,tf,y0,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 8 ⟨ζ,d3x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,y0,d0x0,d1x0,d2x0,d3x0,d3x2,d4x2,trivial⟩
     ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d2x0
      rcases h.neg hz with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d2x0,d2x3,d2x5,ve,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,tf,y0,d2x0,d2x5,ve,d3x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 20 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 21 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 22 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,un,ut,av,hg,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,un,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,un,ut,av,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 23 ⟨ζ,h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ur,ie,hk,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 3 ⟨ζ,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,ie,hs,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,cm,ie,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d2x0,d3x1,d3x3,trivial⟩
      ·rcases step53 k (141) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,d1x0,d2x0,d3x0,trivial⟩
     ·rcases step53 k (141) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,ie,high.eq,wax0,wax1,d1x1,d1x2,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,uv,hg,high.eq,wax0,wax1,d1x0,d1x1,d1x2,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 18 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,ie,high.eq,wax0,wax1,wax2,d1x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,d1x0,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 23 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,uv,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 24 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 25 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 26 ⟨ζ,h.q.hc,h.q.hX,h.bi,h.cz,h.pay.pole.1,un,av,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x2,d0x3,d1x0,d2x0,trivial⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 27 ⟨ζ,d0x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 27 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,trivial⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 4 ⟨ζ,ay,d2x1,d3x0,trivial⟩
       ·rcases step53 p (829) with d4x0|d4x0
        ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 28 ⟨ζ,h.q.hc,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x3,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 29 ⟨ζ,d2x1,d5x1,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 30 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x1,d4x0,trivial⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 31 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x2,d2x3,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 32 ⟨ζ,d2x1,d3x1,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 33 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 34 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 35 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
theorem cLocalF128At256x65_1:Rules53 .f 256 ⟨1874115078,1745051683,-1638890146,379739633,974463391,-1354196004,-98362578,0,313928098,10,24637703,379802191,-703100030,10000,44973642,0,17440449⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 0 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,kz,t0,l0,y0,trivial⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.floor,av,ez,ezr,erz,hz.hw,t0,y0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,rb,ez,ezr,t0,y0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,re,ut,erz,t0,y0,d0x0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,t0,y0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,re,ut,ue,erz,t0,y0,d0x2,d0x3,trivial⟩
   ·rcases h.noGPay with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 16 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 1 ⟨ζ,d0x0,d1x0,trivial⟩
    ·rcases step53 w (-7) with d2x0|d2x0
     ·rcases step53 a (2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,t0,y0,d0x3,d1x0,d3x0,trivial⟩
      ·rcases step53 p (975) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 18 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 19 ⟨ζ,d3x0,d5x1,trivial⟩
       ·rcases step53 k (72) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,y0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,y0,d0x3,d1x0,d3x0,d5x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 22 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ez,ezr,t0,y0,d0x3,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 23 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,rb,ez,ezr,t0,y0,d0x3,trivial⟩
  ·have tf:4*(k-r+w)≤ -256:=by omega
   exact Int.not_lt.mp fun ζ=>FQ.f14 frk0 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uk,ez,kz,kwz,tf,y0,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 28 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 24 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,cm,hg,z0x0,z0x1,d1x0,trivial⟩
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 29 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 25 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,un,ut,uv,cm,hg,z0x0,z0x1,d1x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 26 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,gr,her,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,hL,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 30 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 31 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 32 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 w (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 27 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wax0,wax2,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 28 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,hs,g0x0,wax0,wax2,d1x0,trivial⟩
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 29 ⟨ζ,h.q.he.2,vr,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 30 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,g0x0,wax0,wax2,d0x0,d0x5,d1x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ⟨ζ,h.q.he.2,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,ue,cm,hs,lmu,g0x0,y,d0x0,trivial⟩
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 33 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,g0x0,y,d0x0,d1x0,trivial⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 31 ⟨ζ,g0x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 34 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,hk,rv,g0x0,y,d1x0,d1x1,d2x1,trivial⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases step53 w (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 35 ⟨ζ,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 0 ⟨ζ,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,re,ut,ue,hs,y,d1x0,d1x1,d2x0,d2x1,d4x0,trivial⟩
      ·have vr:=hv d3x0
       rcases splitGap53 h.q.hp (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 32 ⟨ζ,h.q.he.2,vr,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 1 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x1,d3x0,d3x5,d4x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 2 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,y,d1x0,d1x1,d2x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 3 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 4 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 5 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases step53 r (230) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,d0x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 33 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d1x0,d2x1,d2x2,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 8 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 10 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 11 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0,trivial⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 12 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 34 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax2,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 13 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 35 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 0 ⟨ζ,h.q.he.2,d0x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax2,d1x0,d2x0,d3x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 16 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax2,d2x0,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax2,d1x0,d2x1,d2x2,trivial⟩
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 18 ⟨ζ,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax2,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 20 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.floor,uv,av,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 21 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 k (213) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 22 ⟨ζ,h.q.hc,h.bi,h.cz,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·rcases step53 p (834) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 23 ⟨ζ,h.q.hc,h.q.he.2,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 24 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,wax2,d0x0,d0x2,d2x0,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 25 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x3,d2x0,d2x1,d2x5,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 26 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
      ·rcases step53 p (834) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 27 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 28 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 29 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 30 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 31 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 32 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 33 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 34 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk4 35 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 0 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
theorem cLocalF128At256x65_2:Rules53 .f 256 ⟨1845412394,1726505715,-2498390439,399731729,961923459,-1361648168,-125251364,0,275827199,1950586824,24773197,334750477,-681106284,405157071,43872834,11976778,15656420⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -256 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 1 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,t0,l0,x0,y0,trivial⟩
  ·rcases h.zeros60 with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ezr,erz,t0,y0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,rb,ez,ezr,t0,y0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ezr,erz,t0,y0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.oddLimit,un,uv,ay,ez,ezr,erz,t0,y0,d0x3,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,t0,y0,d0x2,d0x3,trivial⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.noGPay with d2x0|⟨d2x0,d2x1⟩|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 5 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,t0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 2 ⟨ζ,d0x0,d2x0,trivial⟩
     ·rcases step53 w (-7) with d3x0|d3x0
      ·rcases step53 a (2) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,h.pay.pole.1,re,ut,ue,t0,y0,d0x3,d1x0,d2x0,d4x0,trivial⟩
       ·rcases step53 p (975) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,t0,y0,d0x0,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 k (72) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,y0,d0x0,d1x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,y0,d0x0,d0x3,d1x0,d2x0,d4x0,d6x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,t0,y0,d0x3,d1x0,d3x0,trivial⟩
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,rb,t0,y0,d0x3,d1x0,d1x1,d1x5,ve,vr,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,erz,t0,y0,d0x3,trivial⟩
  ·have tf:4*(k-r+w)≤ -256:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (31) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 3 ⟨ζ,h.q.hv.1,ez,kwz,tf,d1x0,trivial⟩
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,kwz,y0,d0x0,d2x0,trivial⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,y0,d0x0,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kwz,y0,d0x0,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,ez,y0,d0x0,d1x0,d3x0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,y0,d0x0,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ez,tf,y0,d3x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,tf,y0,d0x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,tf,y0,d0x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,tf,y0,d0x0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,tf,y0,d0x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,tf,y0,d0x0,d3x0,d4x1,d4x2,d4x3,trivial⟩
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 9 ⟨ζ,d3x1,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,uk,y0,d0x0,d1x0,d2x0,d3x0,d3x2,d4x2,trivial⟩
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,tf,y0,d0x0,d0x3,d0x5,ve,d1x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (32) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 11 ⟨ζ,tf,d0x0,ve,d1x1,d2x0,trivial⟩
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,kz,y0,d0x0,d0x5,ve,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk2 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,y0,d0x0,d0x5,d1x0,d2x0,d3x0,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 19 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 14 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 20 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 21 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,cm,ie,gr,her,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 5 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 15 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 6 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 16 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 7 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 17 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 22 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,hk,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk9 8 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·rcases nearDiv53 nuq with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 18 ⟨ζ,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,ie,hk,lmu,xmu,g0x0,y,d0x0,d1x0,trivial⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 23 ⟨ζ,g0x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 19 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,hk,rv,xmu,g0x0,y,d1x0,d1x1,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 20 ⟨ζ,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ur,hk,rv,xmu,y,d1x0,d1x1,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 21 ⟨ζ,h.q.he.1,h.q.hi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,cm,ie,hk,rv,xmu,y,d0x0,d1x0,d2x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 22 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 24 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,hg,ie,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases step53 r (230) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (114) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 25 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 26 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d1x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (115) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 27 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,la,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,d1x0,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,d1x0,d2x1,d2x2,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (115) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 29 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 31 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,hg,ie,la,high.eq,wax0,wax1,wax2,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,ie,g0x0,wax0,wax1,wax2,d0x0,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 33 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
     ·rcases step53 r (170) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 34 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0,trivial⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 p (834) with d4x0|d4x0
        ·rcases step53 k (213) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 35 ⟨ζ,h.q.hc,h.q.hX,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 0 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.ha,h.bi,h.cz,ut,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 1 ⟨ζ,h.q.hc,h.q.hX,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 2 ⟨ζ,h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk5 26 ⟨ζ,d0x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 3 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 4 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x1,d3x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 5 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 6 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x3,d1x0,d2x0,d2x1,d2x5,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (213) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 7 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
      ·rcases step53 p (834) with d3x0|d3x0
       ·rcases step53 a (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 8 ⟨ζ,h.q.he.2,high.eq,g0x0,wax0,d0x2,d0x3,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 9 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x2,d0x3,d1x0,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 10 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d0x2,d1x0,d2x0,d3x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 11 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 12 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 13 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x3,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 16 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 17 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk8 18 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
