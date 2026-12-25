import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.FarkasCore
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 446484530 (.sub (.v 0) (.v 1))) (.mul 163111762 (.v 1))) (.mul (-409856911) (.v 2))) (.mul 100000200 (.v 3))) (.mul 119849754 (.sub (.v 4) (.v 5)))) (.mul (-182572903) (.v 6))) (.mul (-45846919) (.sub (.v 7) (.v 5)))) (.mul 39805591 (.v 8))) (.mul 100000000 (.v 9))) (.mul 20 (.v 10))) (.mul 5097229 (.v 11))) (.mul 2211419 (.v 12))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr4:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr7:FQ.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fr8:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fr11:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr12:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr16:FQ.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr17:FQ.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr18:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr20:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fr21:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fr22:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.neg (.k 2)))
private noncomputable def fr23:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def fr24:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr25:FQ.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fr26:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.neg (.k 3)))
private noncomputable def fr27:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr28:FQ.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr29:FQ.R:=.le (.mul 16 (.add (.neg (.k 3)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr30:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr31:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr32:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr33:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr34:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr35:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr36:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr37:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr38:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr39:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fr40:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr41:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr42:FQ.R:=.le (.mul 16 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr43:FQ.R:=.le (.k 2) (.v 9)
private noncomputable def fr44:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def fr45:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr46:FQ.R:=.le (.v 13) (.add (.k 1) (.sub (.v 13) (.v 14)))
private noncomputable def fr47:FQ.R:=.le (.v 3) (.sub (.v 13) (.mul 2 (.v 7)))
private noncomputable def fr48:FQ.R:=.le (.sub (.v 13) (.v 14)) (.mul 2 (.k 0))
private noncomputable def fr49:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fr50:FQ.R:=.le (.add (.sub (.v 13) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fr51:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 13))
private noncomputable def fr52:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 2))
private noncomputable def fr53:FQ.R:=.le (.mul 2 (.add (.k 2) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr54:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 446484530 (.sub (.v 0) (.v 1))) (.mul 163111762 (.v 1))) (.mul (-409856911) (.v 2))) (.mul 100000200 (.v 3))) (.mul 119849754 (.sub (.v 4) (.v 5)))) (.mul (-182572903) (.v 6))) (.mul (-45846919) (.sub (.v 7) (.v 5)))) (.mul 39805591 (.v 8))) (.mul 239311066 (.v 6))) (.mul 100000000 (.v 9))) (.mul (-86731436) (.v 15))) (.mul 20 (.v 10))) (.mul 5097229 (.v 11))) (.mul 2211419 (.v 12))) (.k 0)
private noncomputable def fr55:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 13)
private noncomputable def fr56:FQ.R:=.le (.k 0) (.sub (.v 13) (.v 14))
private noncomputable def fr57:FQ.R:=.le (.sub (.v 13) (.v 14)) (.v 13)
private noncomputable def fr58:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 8)
private noncomputable def fr59:FQ.R:=.le (.k 16) (.v 15)
private noncomputable def fr60:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr61:FQ.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 12)
private noncomputable def fr62:FQ.R:=.le (.add (.v 13) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fr63:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 446484530 (.sub (.v 0) (.v 1))) (.mul 163111762 (.v 1))) (.mul (-409856911) (.v 2))) (.mul 100000200 (.v 3))) (.mul 119849754 (.sub (.v 4) (.v 5)))) (.mul (-182572903) (.v 6))) (.mul (-45846919) (.sub (.v 7) (.v 5)))) (.mul 39805591 (.v 8))) (.mul 239311066 (.v 6))) (.mul 100000000 (.v 9))) (.mul (-86731436) (.v 13))) (.mul 20 (.v 10))) (.mul 5097229 (.v 11))) (.mul 2211419 (.v 12))) (.k 0)
private noncomputable def fr64:FQ.R:=.le (.sub (.v 13) (.k 16)) (.v 8)
private noncomputable def fr65:FQ.R:=.le (.k 16) (.v 13)
private noncomputable def fr66:FQ.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fr67:FQ.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr68:FQ.R:=.le (.mul (-15) (.k 16)) (.v 12)
private noncomputable def fr69:FQ.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fr70:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 446484530 (.sub (.v 0) (.v 1))) (.mul 163111762 (.v 1))) (.mul (-409856911) (.v 2))) (.mul 100000200 (.v 3))) (.mul 119849754 (.sub (.v 4) (.v 5)))) (.mul (-182572903) (.v 6))) (.mul (-45846919) (.sub (.v 7) (.v 5)))) (.mul 39805591 (.v 8))) (.mul 239311066 (.v 6))) (.mul 100000000 (.v 9))) (.mul (-86731436) (.v 14))) (.mul 20 (.v 10))) (.mul 5097229 (.v 11))) (.mul 2211419 (.v 12))) (.k 0)
private noncomputable def fr71:FQ.R:=.le (.sub (.v 14) (.k 16)) (.v 8)
private noncomputable def fr72:FQ.R:=.le (.k 16) (.v 14)
private noncomputable def fr73:FQ.R:=.le (.add (.mul 2 (.v 14)) (.v 13)) (.add (.v 7) (.v 4))
private noncomputable def fr74:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 16)
private noncomputable def fr75:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr76:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fr77:FQ.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fr78:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr79:FQ.R:=.le (.mul 3 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr80:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr81:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr82:FQ.R:=.le (.v 15) (.k 16)
private noncomputable def fr83:FQ.R:=.le (.mul (-10) (.k 16)) (.v 12)
private noncomputable def fr84:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 13) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fr85:FQ.R:=.le (.v 14) (.k 16)
private noncomputable def fr86:FQ.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fr87:FQ.R:=.le (.v 15) (.mul 2 (.k 16))
private noncomputable def fr88:FQ.R:=.le (.mul 2 (.k 16)) (.v 11)
private noncomputable def fr89:FQ.R:=.le (.mul (-2) (.k 16)) (.v 12)
private noncomputable def fr90:FQ.R:=.le (.v 14) (.mul 2 (.k 16))
private noncomputable def fr91:FQ.R:=.le (.v 15) (.mul 3 (.k 16))
private noncomputable def fr92:FQ.R:=.le (.mul 6 (.k 16)) (.v 12)
private noncomputable def fr93:FQ.R:=.le (.v 14) (.mul 3 (.k 16))
private noncomputable def fr94:FQ.R:=.le (.v 7) (.k 5)
private noncomputable def fr95:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr96:FQ.R:=.le (.add (.k 5) (.k 1)) (.v 7)
private noncomputable def fr97:FQ.R:=.eq (.v 13) (.k 16)
private noncomputable def fr98:FQ.R:=.le (.v 7) (.k 4)
private noncomputable def fr99:FQ.R:=.le (.v 3) (.k 2)
private noncomputable def fr100:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 3)
private noncomputable def fr101:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 7)
private noncomputable def fr102:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def fr103:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fr104:FQ.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fr105:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr106:FQ.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def fr107:FQ.R:=.le (.mul 30 (.k 16)) (.v 12)
private noncomputable def fr108:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr109:FQ.R:=.le (.sub (.v 15) (.k 16)) (.v 11)
private noncomputable def fr110:FQ.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def fr111:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 15))) (.v 12)
private noncomputable def fr112:FQ.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fr113:FQ.R:=.le (.sub (.v 14) (.k 16)) (.v 11)
private noncomputable def fr114:FQ.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def fr115:FQ.R:=.eq (.v 8) (.v 13)
private noncomputable def fr116:FQ.R:=.eq (.v 13) (.mul 3 (.k 16))
private noncomputable def fr117:FQ.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 8))
private noncomputable def fr118:FQ.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 16))
private noncomputable def fr119:FQ.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fr120:FQ.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.k 16)) (.v 8)
private noncomputable def fr122:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr123:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 13)) (.v 4))
private noncomputable def fr124:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 16))
private noncomputable def fr125:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 16))
private noncomputable def fr126:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 13)) (.v 0))
private noncomputable def fr127:FQ.R:=.le (.mul 0 (.k 16)) (.v 12)
private noncomputable def fr128:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fr129:FQ.R:=.le (.mul (-13) (.k 16)) (.v 12)
private noncomputable def fr130:FQ.R:=.le (.v 4) (.k 14)
private noncomputable def fr131:FQ.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fr132:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fr133:FQ.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr134:FQ.R:=.eq (.v 13) (.k 1)
private noncomputable def fr135:FQ.R:=.eq (.v 14) (.k 16)
private noncomputable def fr136:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fr137:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fr138:FQ.R:=.le (.mul (-3) (.k 16)) (.v 12)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def fr140:FQ.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr141:FQ.R:=.le (.v 3) (.k 10)
private noncomputable def fr142:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fr143:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr144:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr145:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fr146:FQ.R:=.le (.mul (-12) (.k 16)) (.v 12)
private noncomputable def fr147:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 13))
private noncomputable def fr148:FQ.R:=.le (.v 4) (.k 10)
private noncomputable def fr149:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13))
private noncomputable def fr150:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fr151:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr152:FQ.R:=.le (.v 3) (.k 13)
private noncomputable def fr153:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr154:FQ.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fr155:FQ.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 13) (.v 0))) (.v 6))
private noncomputable def fr156:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 13)) (.v 4))
private noncomputable def fr157:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 13)) (.k 0)
private noncomputable def fr158:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 13) (.v 14))
private noncomputable def fr159:FQ.R:=.le (.v 4) (.k 11)
private noncomputable def fr160:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr161:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr162:FQ.R:=.le (.add (.k 11) (.k 1)) (.v 4)
private noncomputable def fr163:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr164:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 13)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 15)
private noncomputable def fr165:FQ.R:=.le (.v 15) (.k 71)
private noncomputable def fr166:FQ.R:=.le (.v 7) (.k 22)
private noncomputable def fr167:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 7)
private noncomputable def fr168:FQ.R:=.le (.v 4) (.k 12)
private noncomputable def fr169:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr170:FQ.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def fr171:FQ.R:=.le (.v 9) (.k 0)
private noncomputable def fr172:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr173:FQ.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr174:FQ.R:=.le (.mul (-9) (.k 16)) (.v 12)
private noncomputable def fr175:FQ.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr176:FQ.R:=.eq (.v 14) (.mul 2 (.k 16))
private noncomputable def fr177:FQ.R:=.eq (.v 8) (.v 14)
private noncomputable def fr178:FQ.R:=.le (.mul (-6) (.k 16)) (.v 12)
private noncomputable def fr179:FQ.R:=.eq (.v 14) (.mul 3 (.k 16))
private noncomputable def fr180:FQ.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 8))
@[reducible] private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13],[1,39805591,17264643,29842997,283372768,20,274002835,100000000,74002835,108570068,37277051,(-62723149),5097229,2211419]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr16,fr17],[1,39805591,5097229,37277051,17264643,29842997,283372768,20,274002835,100000000,74002835,145847119,5097279,2211419]⟩,⟨[fr0,fr3,fr18,fr19,fr20,fr21],[0,4,4,4,1,4]⟩,⟨[fr0,fr3,fr18,fr19,fr22,fr23],[0,4,4,4,1,4]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr5,fr6,fr7,fr18,fr10,fr19,fr25,fr26],[2,79611182,10194458,128820460,122848962,566745536,40,251994330,200000000,236325346,291694238,148005670,4422838,11273659]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr6,fr7,fr25,fr28,fr29,fr30],[6,238833546,30583374,359726170,395282096,1408542370,291694238,120,755982990,600000000,13268514,735711248,150106835,1292364514]⟩,⟨[fr0,fr1,fr14,fr2,fr4,fr5,fr31,fr25,fr22,fr32,fr33,fr34,fr35,fr36],[2,79611182,10194458,326223524,566745536,40,200000000,4422838,11273659,367855624,819713822,219849954,148005670,365145806]⟩,⟨[fr0,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr37,fr18,fr25,fr22,fr38,fr39],[2,79611182,10194458,691369330,566745536,40,266862438,200000000,14868108,365145806,4422838,11273659,291694238,439699908]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr40,fr25,fr41,fr42,fr30,fr43],[12,477667092,61166748,1015463680,494552852,3113096080,287377136,240,888034020,26537028,1175411156,226210835,3768774388,1200000000]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr4,fr5,fr31,fr7,fr25,fr41,fr42,fr30,fr44],[2,79611182,10194458,74554102,326223524,566745536,40,125997165,74002835,4422838,439699908,98651318,819713822,291694238]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr4,fr5,fr31,fr7,fr25,fr41,fr42,fr30,fr44],[2,79611182,10194458,74554102,326223524,566745536,40,125997165,74002835,4422838,439699908,98651318,819713822,291694238]⟩,⟨[fr0,fr1,fr14,fr24,fr3,fr4,fr27,fr5,fr31,fr7,fr18,fr20,fr25,fr49],[2,79611182,10194458,251669422,173162378,346895582,219849954,40,125997165,74002835,113476384,11273659,4422838,367855624]⟩,⟨[fr0,fr1,fr14,fr2,fr4,fr5,fr31,fr20,fr25,fr32,fr33,fr34,fr35,fr36],[2,79611182,10194458,326223524,566745536,40,200000000,11273659,4422838,367855624,819713822,219849954,148005670,365145806]⟩,⟨[fr0,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr25,fr41,fr42,fr38,fr39,fr30],[4,159222364,20388916,652447048,1133491072,80,503988660,400000000,8845676,730291612,160025585,583388476,149108204,1490319440]⟩,⟨[fr0,fr20,fr39,fr52,fr33,fr36],[0,1,4,4,(-4),4]⟩,⟨[fr0,fr1,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr37,fr25,fr42,fr38,fr53],[1,39805591,5097229,37277051,163111762,283372768,20,535854076,100000000,409856911,2211419,49325659,145847119,219849954]⟩]
private theorem frk0:FQ.allOk 13 frc0=true:=by decide +kernel
@[reducible] private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr1,fr14,fr3,fr45,fr27,fr5,fr31,fr7,fr46,fr18,fr20,fr25,fr47,fr48,fr49],[2,79611182,10194458,2254535870,442121742,566745536,40,125997165,74002835,693791164,365145806,11273659,4422838,693791164,693791164,2102333534]⟩,⟨[fr70,fr14,fr15,fr2,fr4,fr27,fr5,fr6,fr7,fr55,fr71,fr72,fr60,fr68,fr73,fr74],[10,50972290,130100352,605610606,2102333534,731394146,200,3467105394,1000000000,735711248,398055910,1002164046,437281278,22114190,735711248,115696573]⟩,⟨[fr70,fr2,fr4,fr27,fr5,fr6,fr7,fr55,fr71,fr72,fr60,fr75,fr68,fr73,fr76,fr12],[2,173162262,433476742,100743706,40,673906026,200000000,140637232,79611182,187422774,146001414,32525088,4422838,140637232,16634297,10194458]⟩,⟨[fr70,fr14,fr2,fr4,fr5,fr6,fr7,fr37,fr55,fr71,fr60,fr77,fr78,fr68,fr73,fr79],[2,10194458,493853830,566745536,40,997929536,200000000,605157671,46925845,79611182,167630306,54153980,338620083,4422838,46925845,50000100]⟩,⟨[fr63,fr1,fr45,fr4,fr27,fr5,fr6,fr7,fr37,fr65,fr60,fr81,fr12,fr85,fr83,fr86],[3,119416773,87,704271185,145847119,60,853959176,300000000,475967681,475516940,170214489,(-8306362),15291687,183927812,6634257,183927812]⟩,⟨[fr63,fr1,fr45,fr4,fr27,fr5,fr6,fr7,fr37,fr65,fr60,fr81,fr90,fr88,fr89,fr86],[3,119416773,87,704271185,145847119,60,853959176,300000000,475967681,475516940,170214489,(-8306362),183927812,15291687,6634257,183927812]⟩,⟨[fr63,fr1,fr24,fr4,fr5,fr6,fr7,fr65,fr60,fr81,fr93,fr88,fr92,fr86,fr23,fr94],[2,79611182,1412474934,566745536,40,251994330,200000000,2118411820,819713822,(-200000400),572968673,10194458,4422838,572968673,706237438,291694238]⟩,⟨[fr63,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr60,fr81,fr105,fr113,fr112,fr114,fr86,fr115],[3,65891592,205038001,909309186,145847119,60,377991495,300000000,104322897,(-8306362),270929680,15291687,53074353,6634257,48462972,(-119416773)]⟩,⟨[fr63,fr24,fr4,fr27,fr5,fr6,fr7,fr37,fr60,fr81,fr113,fr114,fr86,fr116,fr117,fr118],[3,87,704271185,145847119,60,853959176,300000000,475967681,170214576,(-8306362),15291687,6634257,183927812,(-13268762),39805591,135464840]⟩,⟨[fr63,fr2,fr104,fr4,fr27,fr5,fr6,fr7,fr60,fr81,fr105,fr114,fr116,fr117,fr119,fr120],[3,315906841,25974348,756219881,93898423,60,377991495,300000000,170214489,(-8306362),341881276,6634257,(-13268762),39805591,15291687,33171285]⟩,⟨[fr63,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr64,fr60,fr81,fr105,fr113,fr114,fr86,fr121],[3,65891592,205038001,909309186,145847119,60,377991495,300000000,66342420,104322897,(-8306362),270929680,15291687,6634257,48462972,53074353]⟩,⟨[fr70,fr3,fr45,fr108,fr80,fr27,fr72,fr122,fr123,fr124],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr70,fr3,fr45,fr108,fr80,fr27,fr72,fr122,fr123,fr125],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr70,fr1,fr3,fr108,fr27,fr5,fr6,fr7,fr72,fr60,fr126,fr122,fr123,fr76,fr12,fr127],[6,238833546,2600860278,31439976,312654164,120,755982990,600000000,930073780,1034220200,693791222,1419022246,(-725231198),353222393,30583374,13268514]⟩,⟨[fr70,fr1,fr14,fr3,fr27,fr5,fr6,fr7,fr55,fr72,fr60,fr126,fr123,fr128,fr129,fr130],[6,238833546,30583374,4051322500,312654164,120,5107369656,600000000,1450462222,3768118272,1034220200,693791222,(-2144253444),353222393,13268514,2838044492]⟩,⟨[fr70,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr72,fr126,fr123,fr128,fr129,fr131,fr30,fr132],[4,159222364,20388916,69058572,550102596,80,503988660,400000000,236462732,291694238,(-291694238),45846919,8845676,522963992,472650692,518646890]⟩,⟨[fr70,fr24,fr72,fr123,fr128,fr134,fr34,fr132],[0,10,12,(-6),1,(-6),2,10]⟩,⟨[fr70,fr2,fr60,fr122,fr123,fr135,fr33,fr134,fr133],[0,2,2,1,1,2,(-2),1,2]⟩,⟨[fr70,fr1,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr72,fr60,fr123,fr136,fr12,fr89],[10,398055910,130100352,605610606,2707944140,731394146,200,3467105394,1000000000,735711248,604108136,437281278,(-735711248),115696573,50972290,22114190]⟩,⟨[fr70,fr1,fr14,fr3,fr4,fr5,fr6,fr7,fr55,fr72,fr60,fr126,fr123,fr137,fr138,fr139],[6,238833546,30583374,371481232,529142612,120,1644016836,600000000,296011282,1242727944,192423424,585546998,(-881558280),142773199,13268514,733552552]⟩,⟨[fr70,fr1,fr14,fr2,fr4,fr5,fr31,fr60,fr123,fr135,fr137,fr138,fr140,fr33,fr134,fr35],[1,39805591,5097229,585546998,283372768,20,100000000,422435236,145847119,378425674,(-25000050),2211419,365697073,(-12578325),145847119,74002835]⟩,⟨[fr70,fr1,fr15,fr4,fr5,fr55,fr60,fr143,fr123,fr144,fr135,fr145,fr12,fr146,fr30,fr43],[3,119416773,293852702,850118304,60,74002835,22208906,145847119,363538522,74002835,403882876,(-75000150),15291687,6634257,837347652,300000000]⟩,⟨[fr70,fr3,fr45,fr108,fr72,fr143,fr123,fr147,fr148],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr70,fr1,fr108,fr4,fr5,fr31,fr7,fr123,fr135,fr145,fr12,fr146,fr30,fr149,fr139,fr150],[2,79611182,34529286,566745536,40,125997165,74002835,128582476,430627824,(-50000100),10194458,4422838,656602060,163111762,439699850,681758710]⟩,⟨[fr70,fr1,fr15,fr2,fr4,fr5,fr31,fr7,fr123,fr135,fr145,fr12,fr146,fr30,fr147,fr140],[2,79611182,261481996,326223524,566745536,40,125997165,74002835,145847119,465157110,(-50000100),10194458,4422838,819713822,145847119,293852789]⟩,⟨[fr70,fr24,fr143,fr123,fr135,fr145,fr30,fr151,fr152],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fr70,fr1,fr2,fr108,fr4,fr5,fr31,fr7,fr72,fr123,fr145,fr12,fr146,fr30,fr153,fr154],[16,636889456,3517598800,365070028,4533964288,320,1007977320,592022680,250247688,(-818975332),501607835,81555664,35382704,7011615880,453905304,3606434540]⟩,⟨[fr70,fr3,fr60,fr143,fr123,fr135,fr145,fr152,fr160],[0,12,12,4,12,8,(-3),12,8]⟩,⟨[fr70,fr1,fr4,fr5,fr31,fr7,fr143,fr123,fr135,fr145,fr12,fr146,fr30,fr161,fr162,fr163],[6,238833546,1700236608,120,377991495,222008505,291694238,875082714,1103777092,(-150000300),30583374,13268514,2407347537,51793929,444017010,787505003]⟩,⟨[fr70,fr3,fr60,fr143,fr123,fr135,fr167,fr168,fr160],[0,3,3,1,3,2,3,3,2]⟩,⟨[fr70,fr1,fr45,fr4,fr5,fr31,fr7,fr143,fr123,fr135,fr145,fr12,fr146,fr30,fr167,fr163],[2,79611182,113476384,566745536,40,125997165,74002835,146566636,439699908,466596144,(-50000100),10194458,4422838,706237438,148005670,260042962]⟩,⟨[fr70,fr3,fr60,fr143,fr123,fr135,fr145,fr152,fr160],[0,12,12,4,12,8,(-3),12,8]⟩]
private theorem frk1:FQ.allOk 15 frc1=true:=by decide +kernel
@[reducible] private noncomputable def frc2:List FQ.C:=[⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr31,fr7,fr20,fr25,fr30,fr50,fr51],[6,238833546,30583374,1095437418,395282096,1408542370,291694238,120,377991495,222008505,217748789,13268514,1292364514,1471422496,735711248]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr31,fr7,fr20,fr25,fr30,fr50,fr51],[6,238833546,30583374,1095437418,395282096,1408542370,291694238,120,377991495,222008505,217748789,13268514,1292364514,1471422496,735711248]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr31,fr7,fr20,fr25,fr30,fr50,fr51],[6,238833546,30583374,1095437418,395282096,1408542370,291694238,120,377991495,222008505,217748789,13268514,1292364514,1471422496,735711248]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr31,fr7,fr20,fr25,fr30,fr50,fr51],[6,238833546,30583374,1095437418,395282096,1408542370,291694238,120,377991495,222008505,217748789,13268514,1292364514,1471422496,735711248]⟩,⟨[fr0,fr1,fr14,fr24,fr2,fr4,fr27,fr5,fr31,fr7,fr20,fr25,fr30,fr50,fr51],[6,238833546,30583374,1095437418,395282096,1408542370,291694238,120,377991495,222008505,217748789,13268514,1292364514,1471422496,735711248]⟩,⟨[fr63,fr14,fr45,fr4,fr27,fr5,fr6,fr7,fr37,fr64,fr65,fr60,fr20,fr61,fr66],[6,30583374,174,1408542370,291694238,120,1707918352,600000000,951935362,238833546,1189867426,340428978,217748789,13268514,735711248]⟩,⟨[fr63,fr14,fr45,fr4,fr27,fr5,fr6,fr7,fr37,fr64,fr65,fr60,fr67,fr68,fr69],[6,30583374,174,1408542370,291694238,120,1707918352,600000000,951935362,238833546,1189867426,340428978,4153181,13268514,735711248]⟩,⟨[fr63,fr24,fr3,fr45,fr95,fr23,fr96],[0,2,7,3,1,2,3]⟩,⟨[fr63,fr1,fr2,fr4,fr5,fr6,fr7,fr37,fr60,fr81,fr97,fr88,fr92,fr28,fr98],[1,39805591,439699879,283372768,20,259265959,100000000,133268794,276588117,(-100000200),86731436,5097229,2211419,219849954,145847119]⟩,⟨[fr63,fr1,fr3,fr27,fr5,fr6,fr7,fr60,fr81,fr95,fr97,fr88,fr92,fr28,fr99],[1,39805591,1163947907,283372768,20,125997165,100000000,419353762,(-253245837),5239996,86731436,5097229,2211419,362615599,719991173]⟩,⟨[fr63,fr1,fr15,fr2,fr4,fr5,fr6,fr7,fr81,fr97,fr88,fr92,fr28,fr30,fr100],[1,39805591,130740998,163111762,283372768,20,125997165,100000000,45846919,86731436,5097229,2211419,74002835,409856911,145847119]⟩,⟨[fr63,fr101,fr34,fr102],[0,1,1,2]⟩,⟨[fr63,fr1,fr2,fr4,fr5,fr31,fr60,fr81,fr97,fr88,fr92,fr101,fr33,fr35,fr103],[1,39805591,219849925,283372768,20,100000000,56738163,119849754,86731436,5097229,2211419,74002835,353118748,74002835,219849954]⟩,⟨[fr63,fr1,fr2,fr104,fr4,fr27,fr5,fr6,fr7,fr60,fr81,fr105,fr97,fr106,fr107],[3,119416773,315906841,25974348,756219881,93898423,60,377991495,300000000,170214489,(-8306362),341881276,260194308,15291687,6634257]⟩,⟨[fr63,fr112,fr97],[0,1,1]⟩,⟨[fr63,fr1,fr14,fr15,fr2,fr4,fr27,fr5,fr6,fr7,fr97,fr128,fr129,fr30,fr133],[6,238833546,30583374,1076140226,395282096,1408542370,291694238,120,755982990,600000000,520388616,(-4153181),13268514,1292364514,735711248]⟩,⟨[fr63,fr1,fr14,fr3,fr80,fr27,fr5,fr6,fr7,fr60,fr97,fr137,fr138,fr140,fr141],[4,159222364,20388916,4655791628,20959984,1154451056,80,503988660,400000000,1677415048,346925744,(-242765845),8845676,1450462396,2879964692]⟩,⟨[fr63,fr1,fr14,fr15,fr2,fr4,fr5,fr6,fr7,fr97,fr137,fr138,fr140,fr30,fr142],[4,159222364,20388916,522963992,652447048,1133491072,80,503988660,400000000,346925744,45846919,8845676,296011340,1639427644,583388476]⟩,⟨[fr63,fr1,fr15,fr2,fr4,fr5,fr31,fr7,fr169,fr97,fr145,fr12,fr146,fr30,fr170],[10,398055910,1150770106,172646430,2833727680,200,629985825,370014175,291694238,2034091312,(-250000500),50972290,22114190,4098569110,1031722588]⟩,⟨[fr63,fr1,fr15,fr2,fr4,fr5,fr31,fr7,fr169,fr97,fr145,fr12,fr146,fr30,fr170],[10,398055910,1150770106,172646430,2833727680,200,629985825,370014175,291694238,2034091312,(-250000500),50972290,22114190,4098569110,1031722588]⟩,⟨[fr63,fr171,fr43],[0,1,1]⟩]
private theorem frk2:FQ.allOk 14 frc2=true:=by decide +kernel
@[reducible] private noncomputable def frc3:List FQ.C:=[⟨[fr54,fr14,fr2,fr4,fr27,fr5,fr6,fr7,fr55,fr56,fr57,fr58,fr59,fr60,fr20,fr61,fr62],[10,50972290,735710958,2102333534,731394146,200,3076804338,1000000000,605610896,130100352,130100352,398055910,1002164046,567381630,56368295,22114190,735711248]⟩,⟨[fr70,fr1,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr72,fr60,fr81,fr12,fr82,fr83,fr84],[5,199027955,65050176,302805303,1353972070,365697073,100,1733552697,500000000,367855624,302054068,218640639,231393146,25486145,91963906,11057095,91963906]⟩,⟨[fr70,fr1,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr72,fr60,fr81,fr87,fr88,fr89,fr84],[5,199027955,65050176,302805303,1353972070,365697073,100,1733552697,500000000,367855624,302054068,218640639,231393146,91963906,25486145,11057095,91963906]⟩,⟨[fr70,fr1,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr72,fr60,fr81,fr91,fr88,fr92,fr84],[5,199027955,65050176,302805303,1353972070,365697073,100,1733552697,500000000,367855624,302054068,218640639,231393146,91963906,25486145,11057095,91963906]⟩,⟨[fr70,fr108,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr71,fr60,fr95,fr105,fr109,fr110,fr111,fr84],[1,21963864,59385610,292758278,50000100,20,253957461,100000000,42653432,39805591,56738163,20154705,14923048,5097229,82308747,2211419,16154324]⟩,⟨[fr54,fr3,fr46,fr60,fr155,fr156,fr157,fr48],[0,3,1,3,1,2,2,1]⟩,⟨[fr54,fr3,fr45,fr57,fr59,fr60,fr155,fr158,fr159],[0,3,2,3,4,1,1,3,6]⟩,⟨[fr70,fr1,fr15,fr2,fr4,fr5,fr31,fr7,fr123,fr135,fr145,fr12,fr146,fr30,fr164,fr165,fr154],[8,318444728,2821996024,61646468,2266982144,160,503988660,296011340,296011340,1285874168,313702343,40777832,17691352,3278855288,59202268,59202268,4422901692]⟩,⟨[fr54,fr15,fr57,fr59,fr156,fr157,fr158,fr166],[0,1,1,4,(-2),1,1,3]⟩,⟨[fr54,fr3,fr46,fr60,fr155,fr156,fr157,fr48],[0,3,1,3,1,2,2,1]⟩,⟨[fr54,fr3,fr45,fr57,fr59,fr60,fr155,fr158,fr159],[0,3,2,3,4,1,1,3,6]⟩,⟨[fr70,fr1,fr15,fr2,fr4,fr5,fr31,fr7,fr123,fr135,fr145,fr12,fr146,fr30,fr164,fr165,fr154],[8,318444728,2821996024,61646468,2266982144,160,503988660,296011340,296011340,1285874168,313702343,40777832,17691352,3278855288,59202268,59202268,4422901692]⟩,⟨[fr54,fr15,fr57,fr59,fr156,fr157,fr158,fr166],[0,1,1,4,(-2),1,1,3]⟩]
private theorem frk3:FQ.allOk 16 frc3=true:=by decide +kernel
@[reducible] private noncomputable def frc4:List FQ.C:=[⟨[fr70,fr1,fr4,fr5,fr31,fr7,fr143,fr123,fr135,fr145,fr12,fr146,fr30,fr161,fr162,fr163],[6,238833546,1700236608,120,377991495,222008505,291694238,875082714,1103777092,(-150000300),30583374,13268514,2407347537,51793929,444017010,787505003]⟩,⟨[fr70,fr3,fr60,fr143,fr123,fr135,fr167,fr168,fr160],[0,3,3,1,3,2,3,3,2]⟩,⟨[fr70,fr1,fr45,fr4,fr5,fr31,fr7,fr143,fr123,fr135,fr145,fr12,fr146,fr30,fr167,fr163],[2,79611182,113476384,566745536,40,125997165,74002835,146566636,439699908,466596144,(-50000100),10194458,4422838,706237438,148005670,260042962]⟩,⟨[fr70,fr24,fr45,fr72,fr123,fr144,fr33,fr134,fr139],[0,3,1,2,(-1),1,(-5),(-1),3]⟩,⟨[fr70,fr1,fr2,fr4,fr5,fr31,fr60,fr123,fr135,fr145,fr12,fr146,fr33,fr134,fr35,fr140],[1,39805591,585546998,283372768,20,100000000,422435236,145847119,378425674,(-25000050),5097229,2211419,(-12578325),145847119,74002835,365697073]⟩,⟨[fr70,fr24,fr2,fr144,fr33,fr134,fr153],[0,2,1,1,(-3),1,1]⟩,⟨[fr70,fr60,fr144,fr33,fr134,fr157],[0,1,1,(-5),1,1]⟩,⟨[fr70,fr60,fr144,fr33,fr134,fr157],[0,1,1,(-5),1,1]⟩,⟨[fr70,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr60,fr143,fr123,fr144,fr172,fr135,fr173,fr174],[3,119416773,15291687,293852702,850118304,60,377991495,300000000,242058773,22105314,66315942,246877990,24869485,403882876,75000150,6634257]⟩,⟨[fr70,fr1,fr14,fr2,fr4,fr5,fr6,fr7,fr60,fr143,fr123,fr144,fr172,fr135,fr68,fr175],[3,119416773,15291687,293852702,850118304,60,377991495,300000000,242058773,22105314,66315942,246877990,24869485,403882876,6634257,75000150]⟩,⟨[fr70,fr14,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr60,fr123,fr144,fr176,fr177,fr178],[3,15291687,131587364,112265238,812383242,150000300,60,762459843,300000000,128156116,38627125,(-128156116),115696573,(-115534697),(-119416773),6634257]⟩,⟨[fr70,fr14,fr15,fr80,fr4,fr27,fr5,fr6,fr7,fr55,fr60,fr123,fr144,fr179,fr180,fr178],[3,15291687,131587364,112265238,812383242,150000300,60,762459843,300000000,128156116,38627125,(-128156116),115696573,(-75729106),39805591,6634257]⟩,⟨[fr70,fr14,fr2,fr4,fr5,fr6,fr7,fr55,fr71,fr60,fr143,fr126,fr123,fr144,fr121,fr178],[9,45875061,1181558706,1650353112,180,1134757875,900000000,261130,11646228,1026438049,65793682,450000900,(-252880984),215502355,346604091,19902771]⟩]
private theorem frk4:FQ.allOk 15 frc4=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payF167:Rules53 .f 16 ⟨446484530,163111762,-409856911,100000200,119849754,-182572903,-45846919,0,39805591,239311066,0,100000000,-86731436,20,5097229,0,2211419⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -16 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 0 ⟨ζ,h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,kz,t0,l0,y0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,ezr,erz,t0,y0,trivial⟩
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases splitGap53 h.q.hp (by decide) (1) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 2 ⟨ζ,h.q.hv.1,ez,kwz,tf,d0x0,trivial⟩
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 3 ⟨ζ,h.q.hv.1,ez,kwz,d1x0,d2x0,trivial⟩
     ·rcases splitMultiple53 hb0 (by decide) (-3) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,ez,kz,kwz,y0,d3x0,trivial⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 5 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,un,ut,y0,d2x0,d3x0,d5x0,trivial⟩
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,y0,d1x0,d4x0,d5x0,d5x3,d5x5,ve,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,ez,y0,d1x0,d4x0,d4x1,trivial⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,uk,y0,d0x0,d1x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.so,h.cz,h.pay.pole.1,ut,ay,ez,tf,y0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,ez,tf,y0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 0 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 2 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d3x3,d3x5,ve,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (2) with d3x0|d3x0
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,y0,d0x0,d1x0,d2x0,d2x1,d4x0,trivial⟩
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 14 ⟨ζ,tf,d2x1,d3x0,d4x0,ve,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f13 frk0 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,uv,y0,d1x0,d2x0,d3x0,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 0 ⟨ζ,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,ya,cm,hg,ie,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 5 ⟨ζ,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 6 ⟨ζ,h.q.hL,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,trivial⟩
   ·rcases hp with d1x0|⟨d1x0,d1x1⟩|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 1 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 2 ⟨ζ,h.q.hi,h.bi,h.so,h.cz,un,ut,av,cm,hg,ie,ef,z0x1,d0x0,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 3 ⟨ζ,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uv,av,cm,ie,her,hw,z0x1,d0x0,d1x0,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 1 ⟨ζ,h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,hL,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 4 ⟨ζ,h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 2 ⟨ζ,h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 5 ⟨ζ,h.q.hc,h.q.hv.2,h.bi,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 3 ⟨ζ,h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·rcases step53 w (5) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 6 ⟨ζ,h.q.hc,h.q.he.2,h.bi,h.cz,un,ut,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 7 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,hs,d1x0,d2x0,trivial⟩
     ·rcases step53 w (4) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 8 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,d2x0,trivial⟩
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·rcases step53 k (2) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 9 ⟨ζ,h.q.hc,h.q.hv.1,h.so,h.cz,un,ut,ie,hk,hs,g0x0,wax1,wax3,d1x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 10 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,hk,g0x0,wax1,wax3,d1x0,d3x0,d4x0,trivial⟩
       ·have vr:=hv d3x0
        rcases step53 k (4) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 11 ⟨ζ,d2x0,d3x3,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 12 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,hk,g0x0,wax1,wax3,d2x0,d3x0,d3x5,d4x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 13 ⟨ζ,h.q.hc,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ie,hk,rv,g0x0,wax0,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 4 ⟨ζ,h.q.ha,h.b0,h.bi,h.so,h.cz,un,ut,av,cm,ie,hs,rv,lmu,g0x0,y,d0x0,trivial⟩
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 14 ⟨ζ,g0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 7 ⟨ζ,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1,trivial⟩
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 8 ⟨ζ,h.q.he.2,h.bi,h.so,h.cz,un,ut,uv,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 9 ⟨ζ,h.q.hi,h.q.hs,h.bi,h.so,h.cz,un,ut,ie,hk,rv,y,d1x0,d1x1,d2x0,d2x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 10 ⟨ζ,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,cm,ie,hk,rv,lmu,y,d0x0,d1x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 11 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 12 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 13 ⟨ζ,h.q.hc,h.q.hv.1,h.q.ha,h.so,h.cz,un,ut,hg,ie,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases step53 r (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.so,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,g0x0,wax0,wax1,d1x0,d2x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 16 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 17 ⟨ζ,h.q.hi,ie,hw,high.eq,g0x0,d1x0,d1x1,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 18 ⟨ζ,h.q.hc,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,hg,ie,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax2,d0x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax2,d0x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,g0x0,wax0,wax2,d0x0,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 21 ⟨ζ,h.q.hc,h.q.he.1,h.bi,h.cz,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 22 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 23 ⟨ζ,h.q.hc,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0,trivial⟩
     ·rcases step53 k (13) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 25 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 26 ⟨ζ,h.q.hc,h.q.hi,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x2,d2x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 5 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0,trivial⟩
      ·rcases step53 p (71) with d3x0|d3x0
       ·rcases step53 r (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 6 ⟨ζ,h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0,trivial⟩
        ·rcases step53 k (13) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 27 ⟨ζ,h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 28 ⟨ζ,h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d4x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 7 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d3x0,d5x0,trivial⟩
       ·rcases step53 w (22) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 8 ⟨ζ,h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0,trivial⟩
        ·rcases step53 r (12) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 29 ⟨ζ,h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 30 ⟨ζ,h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d4x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 18 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d5x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 9 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0,trivial⟩
      ·rcases step53 p (71) with d3x0|d3x0
       ·rcases step53 r (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 10 ⟨ζ,h.q.hv.1,h.q.hv.2,ya,hg,ie,lm,d2x0,d4x0,trivial⟩
        ·rcases step53 k (13) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk1 31 ⟨ζ,h.q.hv.1,ie,lm,high.eq,g0x0,wax0,d5x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 0 ⟨ζ,h.q.hc,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x2,d4x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 11 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x3,d3x0,d5x0,trivial⟩
       ·rcases step53 w (22) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 12 ⟨ζ,h.q.he.1,ya,hg,high.eq,d1x1,d2x0,d4x0,trivial⟩
        ·rcases step53 r (12) with d5x0|d5x0
         ·rcases step53 e (0) with d6x0|d6x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 1 ⟨ζ,h.q.hv.1,ie,lm,high.eq,g0x0,d4x0,d5x0,d6x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 2 ⟨ζ,h.q.hc,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d4x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 19 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,high.w5,g0x0,wax0,wax1,wax2,d0x0,d5x0,trivial⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 frk2 20 ⟨ζ,d0x4,d1x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (5) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 3 ⟨ζ,h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d0x0,d0x1,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 4 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 5 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x0,d0x1,d1x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 6 ⟨ζ,ie,high.w2,d0x0,d0x1,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 7 ⟨ζ,ie,high.w2,d0x0,d0x1,d1x1,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,ie,lm,high.eq,high.w2,high.w5,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 10 ⟨ζ,h.q.hL,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 11 ⟨ζ,h.q.hL,h.q.he.1,h.b0,h.bi,h.so,h.cz,un,ut,av,ie,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f15 frk4 12 ⟨ζ,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,av,cm,ie,lm,la,high.eq,high.w2,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
