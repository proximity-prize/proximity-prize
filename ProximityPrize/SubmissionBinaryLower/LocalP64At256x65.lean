import ProximityPrize.SubmissionBinaryLower.PriceSiteF128y60
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCore
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fr0:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18324967 (.sub (.v 0) (.v 1))) (.mul 17589418 (.v 1))) (.mul (-16520460) (.v 2))) (.mul 4260859 (.v 3))) (.mul 9389746 (.sub (.v 4) (.v 5)))) (.mul (-13650004) (.v 6))) (.mul (-3550398) (.sub (.v 7) (.v 5)))) (.mul 862866 (.v 8))) (.mul 248347 (.v 9))) (.mul 1969607 (.v 10))) (.mul 1175326 (.v 11))) (.mul 198474 (.v 12))) (.mul 290045 (.v 13))) (.mul 477100 (.v 14))) (.k 0)
private noncomputable def fr1:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def fr2:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def fr3:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def fr4:FQ.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr5:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def fr6:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def fr7:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def fr8:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def fr9:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr10:FQ.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fr11:FQ.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fr12:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fr13:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def fr14:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def fr15:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def fr16:FQ.R:=.le (.k 256) (.v 11)
private noncomputable def fr17:FQ.R:=.le (.mul 0 (.k 256)) (.v 14)
private noncomputable def fr18:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def fr19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def fr20:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fr21:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def fr22:FQ.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 15)
private noncomputable def fr23:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fr24:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr25:FQ.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fr26:FQ.R:=.le (.neg (.k 256)) (.v 12)
private noncomputable def fr27:FQ.R:=.le (.mul (-2) (.k 256)) (.v 13)
private noncomputable def fr28:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def fr29:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def fr30:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def fr31:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fr32:FQ.R:=.le (.mul (-3) (.k 256)) (.v 14)
private noncomputable def fr33:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr34:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 15)
private noncomputable def fr35:FQ.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 15))) (.k 2)) (.mul 3 (.add (.add (.v 9) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fr36:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def fr37:FQ.R:=.le (.v 15) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fr38:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul 2 (.v 7)))
private noncomputable def fr39:FQ.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fr40:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def fr41:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr42:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.sub (.add (.v 15) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 9))
private noncomputable def fr43:FQ.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 15))
private noncomputable def fr44:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr45:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 15)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 9))
private noncomputable def fr46:FQ.R:=.le (.v 9) (.k 1179)
private noncomputable def fr47:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def fr48:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def fr49:FQ.R:=.le (.v 15) (.k 3)
private noncomputable def fr50:FQ.R:=.le (.add (.k 3) (.k 1)) (.v 15)
private noncomputable def fr51:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fr52:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def fr53:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def fr54:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def fr55:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def fr56:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def fr57:FQ.R:=.le (.add (.k 1179) (.k 1)) (.v 9)
private noncomputable def fr58:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 15)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 15))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 15)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 9))
private noncomputable def fr59:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def fr60:FQ.R:=.le (.sub (.mul 5 (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0)))) (.mul 40 (.v 4))) (.mul 3 (.add (.add (.v 9) (.mul 8 (.v 10))) (.mul 4 (.v 5))))
private noncomputable def fr61:FQ.R:=.le (.mul 2 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr62:FQ.R:=.le (.mul (-6) (.k 256)) (.v 14)
private noncomputable def fr63:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fr64:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fr65:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 256))
private noncomputable def fr66:FQ.R:=.le (.neg (.k 256)) (.v 13)
private noncomputable def fr67:FQ.R:=.le (.mul (-2) (.k 256)) (.v 14)
private noncomputable def fr68:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (-2) (.k 256))
private noncomputable def fr69:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 14)
private noncomputable def fr70:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 18324967 (.sub (.v 0) (.v 1))) (.mul 17589418 (.v 1))) (.mul (-16520460) (.v 2))) (.mul 4260859 (.v 3))) (.mul 9389746 (.sub (.v 4) (.v 5)))) (.mul (-13650004) (.v 6))) (.mul (-3550398) (.sub (.v 7) (.v 5)))) (.mul 862866 (.v 8))) (.mul 50 (.v 6))) (.mul 248347 (.v 9))) (.mul 1969607 (.v 10))) (.mul (-4526584) (.v 11))) (.mul 1175326 (.v 12))) (.mul 198474 (.v 13))) (.mul 290045 (.v 14))) (.mul 477100 (.v 15))) (.k 0)
private noncomputable def fr71:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fr72:FQ.R:=.le (.sub (.v 11) (.k 256)) (.v 8)
private noncomputable def fr73:FQ.R:=.le (.add (.mul (-6) (.k 256)) (.mul 1 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))))) (.v 15)
private noncomputable def fr74:FQ.R:=.le (.sub (.mul 2 (.v 11)) (.v 0)) (.v 4)
private noncomputable def fr75:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def fr76:FQ.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 16)
private noncomputable def fr77:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 0)
private noncomputable def fr78:FQ.R:=.le (.add (.mul 2 (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def fr79:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.k 256)
private noncomputable def fr80:FQ.R:=.le (.mul (-6) (.k 256)) (.v 15)
private noncomputable def fr81:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 256))
private noncomputable def fr82:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fr83:FQ.R:=.le (.add (.k 256) (.v 6)) (.v 4)
private noncomputable def fr84:FQ.R:=.eq (.v 11) (.k 256)
private noncomputable def fr85:FQ.R:=.le (.v 3) (.k 128)
private noncomputable def fr86:FQ.R:=.le (.add (.k 128) (.k 1)) (.v 3)
private noncomputable def fr87:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def fr88:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def fr89:FQ.R:=.eq (.v 11) (.mul 2 (.k 256))
private noncomputable def fr90:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def fr91:FQ.R:=.eq (.v 11) (.mul 3 (.k 256))
private noncomputable def fr92:FQ.R:=.le (.mul 2 (.v 11)) (.mul 3 (.v 8))
private noncomputable def fr93:FQ.R:=.le (.mul 4 (.k 256)) (.v 11)
private noncomputable def fr94:FQ.R:=.le (.mul 4 (.k 256)) (.v 8)
private noncomputable def fr95:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def fr96:FQ.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fr97:FQ.R:=.le (.v 4) (.k 257)
private noncomputable def fr98:FQ.R:=.le (.add (.k 257) (.k 1)) (.v 4)
private noncomputable def fr99:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 128))
private noncomputable def fr100:FQ.R:=.le (.mul 2 (.add (.k 128) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr101:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def fr102:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fr103:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def fr104:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def fr105:FQ.R:=.le (.mul 3 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr106:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fr107:FQ.R:=.le (.neg (.k 256)) (.v 14)
private noncomputable def fr108:FQ.R:=.le (.v 17) (.k 256)
private noncomputable def fr109:FQ.R:=.le (.mul (-4) (.k 256)) (.v 15)
private noncomputable def fr110:FQ.R:=.le (.mul 4 (.sub (.sub (.add (.v 16) (.mul 2 (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fr111:FQ.R:=.le (.v 16) (.k 256)
private noncomputable def fr112:FQ.R:=.le (.sub (.mul 4 (.v 11)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fr113:FQ.R:=.le (.v 17) (.mul 2 (.k 256))
private noncomputable def fr114:FQ.R:=.le (.mul 2 (.k 256)) (.v 13)
private noncomputable def fr115:FQ.R:=.le (.mul 1 (.k 256)) (.v 15)
private noncomputable def fr116:FQ.R:=.le (.v 16) (.mul 2 (.k 256))
private noncomputable def fr117:FQ.R:=.le (.v 17) (.mul 3 (.k 256))
private noncomputable def fr118:FQ.R:=.le (.k 256) (.v 14)
private noncomputable def fr119:FQ.R:=.le (.mul 6 (.k 256)) (.v 15)
private noncomputable def fr120:FQ.R:=.le (.v 16) (.mul 3 (.k 256))
private noncomputable def fr121:FQ.R:=.le (.mul 4 (.k 256)) (.v 13)
private noncomputable def fr122:FQ.R:=.le (.mul 3 (.k 256)) (.v 14)
private noncomputable def fr123:FQ.R:=.le (.v 3) (.k 0)
private noncomputable def fr124:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def fr125:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def fr126:FQ.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fr127:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fr128:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def fr129:FQ.R:=.le (.k 2) (.add (.v 4) (.v 0))
private noncomputable def fr130:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fr131:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fr132:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr133:FQ.R:=.le (.sub (.v 17) (.k 256)) (.v 13)
private noncomputable def fr134:FQ.R:=.le (.sub (.v 17) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr135:FQ.R:=.le (.mul 2 (.k 256)) (.v 11)
private noncomputable def fr136:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 17))) (.v 15)
private noncomputable def fr137:FQ.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fr138:FQ.R:=.le (.sub (.v 16) (.k 256)) (.v 13)
private noncomputable def fr139:FQ.R:=.le (.sub (.v 16) (.mul 2 (.k 256))) (.v 14)
private noncomputable def fr140:FQ.R:=.le (.add (.mul (-2) (.k 256)) (.mul 2 (.v 16))) (.v 15)
private noncomputable def fr141:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fr142:FQ.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 11)) (.v 16)) (.v 4))
private noncomputable def fr143:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 256))
private noncomputable def fr144:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 256))
private noncomputable def fr145:FQ.R:=.le (.v 4) (.k 255)
private noncomputable def fr146:FQ.R:=.le (.add (.k 255) (.k 1)) (.v 4)
private noncomputable def fr147:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 127))
private noncomputable def fr148:FQ.R:=.le (.mul 2 (.add (.k 127) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr149:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def fr150:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 256))
private noncomputable def fr151:FQ.R:=.le (.mul (-3) (.k 256)) (.v 15)
private noncomputable def fr152:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 256))
private noncomputable def fr153:FQ.R:=.le (.mul (-2) (.k 256)) (.v 15)
private noncomputable def fr154:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 256))
private noncomputable def fr155:FQ.R:=.le (.v 4) (.k 179)
private noncomputable def fr156:FQ.R:=.le (.v 4) (.k 178)
private noncomputable def fr157:FQ.R:=.le (.add (.k 178) (.k 1)) (.v 4)
private noncomputable def fr158:FQ.R:=.le (.v 3) (.k 165)
private noncomputable def fr159:FQ.R:=.le (.mul 0 (.k 256)) (.v 15)
private noncomputable def fr160:FQ.R:=.le (.add (.k 165) (.k 1)) (.v 3)
private noncomputable def fr161:FQ.R:=.le (.sub (.v 16) (.v 17)) (.v 16)
private noncomputable def fr162:FQ.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr163:FQ.R:=.le (.add (.k 179) (.k 1)) (.v 4)
private noncomputable def fr164:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 89))
private noncomputable def fr165:FQ.R:=.le (.mul 2 (.add (.k 89) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr166:FQ.R:=.le (.v 16) (.k 1)
private noncomputable def fr167:FQ.R:=.le (.v 16) (.add (.k 1) (.sub (.v 16) (.v 17)))
private noncomputable def fr168:FQ.R:=.le (.k 2) (.v 16)
private noncomputable def fr169:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 0))
private noncomputable def fr170:FQ.R:=.le (.v 4) (.k 180)
private noncomputable def fr171:FQ.R:=.le (.add (.k 180) (.k 1)) (.v 4)
private noncomputable def fr172:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr173:FQ.R:=.le (.add (.mul 3 (.sub (.v 16) (.v 0))) (.v 6)) (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 11))))
private noncomputable def fr174:FQ.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fr175:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 256))
private noncomputable def fr176:FQ.R:=.le (.mul 7 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr177:FQ.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 9)
private noncomputable def fr178:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 84))
private noncomputable def fr179:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def fr180:FQ.R:=.le (.v 3) (.k 277)
private noncomputable def fr181:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr182:FQ.R:=.le (.mul 2 (.add (.k 84) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr183:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def fr184:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fr185:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16))
private noncomputable def fr186:FQ.R:=.le (.add (.k 277) (.k 1)) (.v 3)
private noncomputable def fr187:FQ.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fr188:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 7 (.k 256))
private noncomputable def fr189:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def fr190:FQ.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def fr191:FQ.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fr192:FQ.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 9)
private noncomputable def fr193:FQ.R:=.le (.mul 8 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr194:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 9 (.k 256))
private noncomputable def fr195:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 10 (.k 256))
private noncomputable def fr196:FQ.R:=.le (.mul 11 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr197:FQ.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 15 (.k 256))
private noncomputable def fr198:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 255))
private noncomputable def fr199:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 0))
private noncomputable def fr200:FQ.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 256))
private noncomputable def fr201:FQ.R:=.le (.mul 2 (.add (.k 255) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr202:FQ.R:=.le (.mul 4 (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr203:FQ.R:=.le (.v 4) (.k 512)
private noncomputable def fr204:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 4)
private noncomputable def fr205:FQ.R:=.le (.v 7) (.k 1024)
private noncomputable def fr206:FQ.R:=.le (.add (.k 1024) (.k 1)) (.v 7)
private noncomputable def fr207:FQ.R:=.le (.v 3) (.k 512)
private noncomputable def fr208:FQ.R:=.le (.add (.k 512) (.k 1)) (.v 3)
private noncomputable def fr209:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 256))
private noncomputable def fr210:FQ.R:=.le (.mul 2 (.add (.k 256) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr211:FQ.R:=.le (.mul 17 (.k 256)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fr212:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1804296850 (.sub (.v 0) (.v 1))) (.mul 1768336785 (.v 1))) (.mul (-1660918710) (.v 2))) (.mul 422333818 (.v 3))) (.mul 949996320 (.sub (.v 4) (.v 5)))) (.mul (-1372323118) (.v 6))) (.mul (-378379284) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 24967287 (.v 9))) (.mul 165928115 (.v 10))) (.mul 15000010000 (.v 11))) (.mul 14414262 (.v 12))) (.mul 33294267 (.v 13))) (.mul 46554255 (.v 14))) (.k 0)
private noncomputable def fr213:FQ.R:=.le (.sub (.v 15) (.v 16)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fr214:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def fr215:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 1804296850 (.sub (.v 0) (.v 1))) (.mul 1768336785 (.v 1))) (.mul (-1660918710) (.v 2))) (.mul 422333818 (.v 3))) (.mul 949996320 (.sub (.v 4) (.v 5)))) (.mul (-1372323118) (.v 6))) (.mul (-378379284) (.sub (.v 7) (.v 5)))) (.mul 15000000020 (.v 8))) (.mul 1975028977 (.v 6))) (.mul 24967287 (.v 9))) (.mul 165928115 (.v 10))) (.mul (-436857381) (.v 11))) (.mul 15000010000 (.v 12))) (.mul 14414262 (.v 13))) (.mul 33294267 (.v 14))) (.mul 46554255 (.v 15))) (.k 0)
private noncomputable def fr216:FQ.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fr217:FQ.R:=.le (.v 4) (.k 204)
private noncomputable def fr218:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 102))
private noncomputable def fr219:FQ.R:=.le (.add (.k 204) (.k 1)) (.v 4)
private noncomputable def fr220:FQ.R:=.le (.mul 2 (.add (.k 102) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr221:FQ.R:=.le (.v 4) (.k 170)
private noncomputable def fr222:FQ.R:=.le (.v 10) (.k 191)
private noncomputable def fr223:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 85))
private noncomputable def fr224:FQ.R:=.le (.v 9) (.k 793)
private noncomputable def fr225:FQ.R:=.le (.v 3) (.k 276)
private noncomputable def fr226:FQ.R:=.le (.add (.k 170) (.k 1)) (.v 4)
private noncomputable def fr227:FQ.R:=.le (.v 9) (.k 848)
private noncomputable def fr228:FQ.R:=.le (.add (.k 276) (.k 1)) (.v 3)
private noncomputable def fr229:FQ.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fr230:FQ.R:=.le (.mul 2 (.add (.k 85) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fr231:FQ.R:=.le (.v 9) (.k 816)
private noncomputable def fr232:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 47))
private noncomputable def fr233:FQ.R:=.le (.mul 4 (.add (.k 47) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr234:FQ.R:=.le (.sub (.v 16) (.v 17)) (.mul 2 (.k 1))
private noncomputable def fr235:FQ.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 16) (.v 17))
private noncomputable def fr236:FQ.R:=.le (.v 4) (.k 172)
private noncomputable def fr237:FQ.R:=.le (.add (.k 172) (.k 1)) (.v 4)
private noncomputable def fr238:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def fr239:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fr240:FQ.R:=.le (.v 9) (.k 823)
private noncomputable def fr241:FQ.R:=.le (.add (.k 823) (.k 1)) (.v 9)
private noncomputable def fr242:FQ.R:=.le (.v 9) (.k 795)
private noncomputable def fr243:FQ.R:=.le (.v 10) (.k 192)
private noncomputable def fr244:FQ.R:=.le (.add (.k 192) (.k 1)) (.v 10)
private noncomputable def fr245:FQ.R:=.le (.sub (.v 10) (.mul 2 (.v 5))) (.mul 4 (.k 48))
private noncomputable def fr246:FQ.R:=.le (.mul 4 (.add (.k 48) (.k 1))) (.sub (.v 10) (.mul 2 (.v 5)))
private noncomputable def fr247:FQ.R:=.le (.v 9) (.k 830)
private noncomputable def fr248:FQ.R:=.le (.add (.k 191) (.k 1)) (.v 10)
private noncomputable def fr249:FQ.R:=.le (.add (.k 795) (.k 1)) (.v 9)
private noncomputable def fr250:FQ.R:=.le (.add (.k 816) (.k 1)) (.v 9)
private noncomputable def fr251:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul 2 (.v 9))
private noncomputable def fr252:FQ.R:=.le (.v 9) (.k 2109)
private noncomputable def fr253:FQ.R:=.le (.add (.k 2109) (.k 1)) (.v 9)
private noncomputable def fr254:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 16)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 21)) (.mul 15 (.v 16))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 9))
private noncomputable def frc0:List FQ.C:=[⟨[fr0,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[2,1725732,8776173,1470497,601,2350652,496694,3939214,899148,10780750,898547,15620711,(-8520516),396948,580090,954200]⟩,⟨[fr0,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[2,1725732,8776173,1470497,601,496694,3939214,899148,10780750,898547,15620711,(-8520516),396948,580090,2350652,954200]⟩,⟨[fr0,fr1,fr26,fr2,fr3,fr4,fr5,fr6,fr7,fr39,fr63,fr31,fr64,fr65,fr66,fr67],[2,1725732,396948,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,4694873,580090,954200]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr6,fr7,fr39,fr63,fr31,fr64,fr65,fr16,fr17],[2,1725732,396948,580090,35177634,35870,1435228,496694,3758281,180933,11316830,27300008,13113924,4694873,2350652,954200]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr4,fr5,fr6,fr7,fr39,fr63,fr31,fr64,fr68,fr69],[2,1725732,396948,580090,35177634,35870,1435228,2350652,496694,3758281,180933,11316830,27300008,13113924,3740673,954200]⟩,⟨[fr212,fr1,fr2,fr3,fr4,fr5,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr15],[1,15000000020,425756410,35956555,3510,15000010000,24967287,165928115,29753273,541870783,29749763,800702572,(-422326798),14414262,33294267,46554255]⟩,⟨[fr212,fr1,fr2,fr3,fr4,fr6,fr7,fr8,fr9,fr10,fr11,fr12,fr13,fr14,fr16,fr17],[1,15000000020,425756410,35956555,3510,24967287,165928115,29753273,541870783,29749763,800702572,(-422326798),14414262,33294267,15000010000,46554255]⟩,⟨[fr212,fr1,fr26,fr36,fr2,fr21,fr4,fr5,fr6,fr39,fr63,fr31,fr64,fr65,fr66,fr67],[3,45000000060,43242786,1378022408,3473894786,453072101,560952296,45000030000,74901861,497784345,719282418,2738946946,2275803404,712497240,99882801,139662765]⟩,⟨[fr212,fr1,fr26,fr27,fr36,fr2,fr21,fr4,fr6,fr39,fr63,fr31,fr64,fr65,fr16,fr17],[3,45000000060,43242786,99882801,1378022408,3473894786,453072101,560952296,74901861,497784345,719282418,2738946946,2275803404,712497240,45000030000,139662765]⟩,⟨[fr212,fr1,fr26,fr27,fr36,fr2,fr21,fr4,fr5,fr6,fr39,fr63,fr31,fr64,fr68,fr69],[3,45000000060,43242786,99882801,1378022408,3473894786,453072101,560952296,45000030000,74901861,497784345,719282418,2738946946,2275803404,572834475,139662765]⟩]
private theorem frk0:FQ.allOk 15 frc0=true:=by decide +kernel
private noncomputable def frc1:List FQ.C:=[⟨[fr0,fr18,fr19,fr20,fr21,fr4,fr22,fr23,fr24,fr25],[0,1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr28,fr29,fr3,fr5,fr30,fr31,fr10,fr11,fr23,fr24,fr32,fr33],[36,31063176,7145064,10441620,239275034,26014942,24697348,26479764,42311736,5001278,99393998,85412194,281896604,295676824,(-87742427),17175600,3939214]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr29,fr3,fr5,fr34,fr31,fr10,fr11,fr23,fr24,fr32,fr35,fr33],[108,93189528,21435192,31324860,685800330,26096368,79439292,126935208,108011012,418212666,94220064,877673102,975077854,(-283232393),51526800,5001278,11817642]⟩,⟨[fr0,fr1,fr26,fr27,fr36,fr2,fr3,fr5,fr37,fr7,fr8,fr31,fr10,fr24,fr32,fr35,fr38],[3,2588598,595422,870135,214531,24488709,2206647,3525978,34609386,5908821,2617224,29426112,10067634,(-15262762),1431300,248347,38334591]⟩,⟨[fr0,fr1,fr26,fr27,fr18,fr2,fr19,fr28,fr3,fr5,fr37,fr39,fr11,fr24,fr32,fr40,fr41],[4,3451464,793896,1160180,8930122,3350676,46077616,3489632,2942196,4701304,4966940,11678696,61046668,(-9227799),1908400,3800268,496694]⟩,⟨[fr0,fr1,fr26,fr27,fr36,fr2,fr19,fr3,fr5,fr37,fr7,fr8,fr10,fr11,fr24,fr32,fr42],[4,3451464,793896,1160180,7448006,13284556,23255240,2942196,4701304,14900820,7878428,23357392,23357392,21311148,(-9227799),1908400,496694]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr29,fr3,fr5,fr7,fr39,fr9,fr10,fr11,fr24,fr32,fr43,fr44],[4,3451464,793896,1160180,31459516,4808,2942196,4701304,492688,7385740,3345868,2620022,46150656,(-9227799),1908400,7448006,496694]⟩,⟨[fr0,fr1,fr26,fr27,fr3,fr5,fr37,fr39,fr31,fr24,fr32,fr40,fr45,fr46,fr47,fr48,fr49],[348,300277368,69068952,100935660,255971052,409013448,6281464390,1016046552,4261919002,(-1347259513),166030800,330623316,97656478,108888200,1487201078,3141071244,1531053850]⟩,⟨[fr0,fr1,fr26,fr27,fr36,fr2,fr3,fr5,fr37,fr39,fr11,fr24,fr32,fr40,fr45,fr47,fr50],[4,3451464,793896,1160180,50673158,1605860,2942196,4701304,46447276,11678696,1443388,(-9227799),1908400,3800268,496694,63195064,6711756]⟩,⟨[fr0,fr1,fr26,fr27,fr36,fr3,fr5,fr37,fr7,fr39,fr9,fr31,fr24,fr32,fr45,fr47,fr51],[4,3451464,793896,1160180,32143750,2942196,4701304,39735520,3633182,4245246,14866900,5105896,(-9227799),1908400,496694,60975944,1443388]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr3,fr5,fr7,fr24,fr32,fr45,fr46,fr52,fr53,fr54,fr55,fr56],[60,51771960,11908440,17402700,727292286,44132940,70519560,118176420,(-142025455),28626000,7811257,721694,991227600,624900560,350360880,779943955,1443936860]⟩,⟨[fr0,fr1,fr26,fr27,fr2,fr19,fr3,fr5,fr37,fr7,fr8,fr10,fr11,fr24,fr32,fr45,fr57],[300,258859800,59542200,87013500,2933299252,3233840360,220664700,352597800,192320,590882100,1751708240,1751756320,2343232860,(-319588465),143130000,2404,74499292]⟩,⟨[fr0,fr1,fr26,fr27,fr36,fr2,fr3,fr5,fr37,fr7,fr8,fr31,fr10,fr11,fr24,fr32,fr58],[4,3451464,793896,1160180,10835486,19830956,2942196,4701304,34768580,7878428,3489632,16480280,13423512,11377268,(-9227799),1908400,496694]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr3,fr30,fr59,fr60,fr31,fr10,fr11,fr22,fr23,fr24,fr16,fr17],[24,20708784,4763376,6961080,67601696,17653176,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,(-45364238),28207824,11450400]⟩,⟨[fr0,fr1,fr26,fr27,fr19,fr3,fr5,fr30,fr59,fr60,fr31,fr10,fr11,fr22,fr23,fr61,fr62],[24,20708784,4763376,6961080,67601696,17653176,28207824,51507,120049800,1969607,191004442,21864918,114679229,51507,191482429,45364238,11450400]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr20,fr21,fr4,fr13,fr6,fr7,fr71,fr63,fr72,fr16,fr73,fr74],[1,198474,290045,13649954,10030747,6998383,906449,1641998,1175326,248347,1969607,2954085,2885263,862866,11298974,477100,7481346]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr20,fr21,fr4,fr13,fr6,fr7,fr71,fr72,fr16,fr79,fr80,fr74],[12,2381688,3480540,163799448,28040548,3193232,22418440,31245028,14103912,2980164,23635284,70072176,10354392,158669792,2839937,5725200,101317204]⟩,⟨[fr70,fr67,fr36,fr2,fr20,fr21,fr4,fr13,fr6,fr7,fr71,fr72,fr16,fr81,fr14,fr80,fr74],[12,3480540,163799448,28040548,3193232,22418440,31245028,14103912,2980164,23635284,70072176,10354392,158669792,2839937,2381688,5725200,101317204]⟩,⟨[fr70,fr1,fr67,fr2,fr21,fr13,fr6,fr7,fr82,fr83,fr81,fr14,fr80,fr47,fr84,fr54,fr85],[1,862866,290045,2703755,3169754,1175326,248347,1969607,3905303,9744651,(-1065052),198474,477100,899248,4526584,5839348,7809955]⟩,⟨[fr70,fr1,fr67,fr36,fr2,fr3,fr13,fr6,fr7,fr83,fr81,fr14,fr80,fr47,fr84,fr54,fr86],[2,1725732,580090,15621212,35178836,1471098,2350652,496694,3939214,11678696,1775199,396948,954200,33040920,9053168,11678696,15622514]⟩,⟨[fr70,fr36,fr98,fr99],[0,1,1,1]⟩,⟨[fr70,fr1,fr67,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr81,fr14,fr80,fr52,fr54,fr84,fr100],[12,10354392,3480540,62482244,126164520,22418440,31245028,14103912,2980164,23635284,2839937,2381688,5725200,73265408,70072176,54319008,101317204]⟩,⟨[fr70,fr1,fr19,fr21,fr4,fr13,fr6,fr7,fr8,fr9,fr106,fr84,fr121,fr122,fr119,fr123,fr124],[1,862866,14721964,7075057,7810606,1175326,248347,1969607,7810606,13649954,(-4260208),4526584,198474,290045,477100,15620561,18756805]⟩,⟨[fr70,fr1,fr36,fr21,fr4,fr13,fr6,fr7,fr125,fr126,fr84,fr121,fr122,fr119,fr47,fr54,fr127],[6,5177196,31241122,8369283,12782577,7051956,1490082,11817642,50658602,2839937,27159504,1190844,1740270,2862600,36632704,35036088,63082260]⟩,⟨[fr70,fr1,fr36,fr3,fr13,fr6,fr63,fr106,fr84,fr121,fr122,fr119,fr47,fr123,fr128,fr87,fr129],[1,862866,13649954,735549,1175326,248347,11750070,3550398,4526584,198474,290045,477100,16520460,3938813,5910722,1969607,5839348]⟩,⟨[fr70,fr1,fr36,fr2,fr3,fr13,fr6,fr7,fr9,fr106,fr84,fr121,fr122,fr119,fr47,fr130],[1,862866,7810606,11750070,735549,1175326,248347,1969607,5839348,3550398,4526584,198474,290045,477100,16520460,7811257]⟩,⟨[fr70,fr36,fr56,fr131],[0,1,1,1]⟩,⟨[fr70,fr1,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr126,fr84,fr121,fr122,fr119,fr52,fr54,fr132],[6,5177196,31241122,63082260,8369283,12782577,7051956,1490082,11817642,2839937,27159504,1190844,1740270,2862600,36632704,35036088,50658602]⟩,⟨[fr70,fr36,fr146,fr147],[0,1,1,1]⟩,⟨[fr70,fr19,fr20,fr21,fr4,fr102,fr141,fr81,fr148],[0,14,4,2,2,2,6,1,2]⟩,⟨[fr70,fr19,fr20,fr21,fr4,fr154,fr157,fr158],[0,28,12,4,4,(-1),4,12]⟩,⟨[fr70,fr1,fr66,fr36,fr20,fr3,fr13,fr6,fr7,fr84,fr154,fr15,fr159,fr127,fr157,fr54,fr160],[2,1725732,396948,27299908,33040920,1471098,2350652,496694,3939214,9053168,1775199,580090,954200,68219756,11678696,11678696,15622514]⟩,⟨[fr70,fr36,fr163,fr164],[0,1,1,1]⟩,⟨[fr70,fr1,fr66,fr36,fr2,fr21,fr4,fr13,fr6,fr84,fr154,fr15,fr159,fr47,fr54,fr87,fr165],[12,10354392,2381688,62482244,126164520,22418440,31245028,14103912,2980164,54319008,2839937,3480540,5725200,73265408,70072176,23635284,101317204]⟩,⟨[fr70,fr36,fr163,fr164],[0,1,1,1]⟩,⟨[fr70,fr1,fr66,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr84,fr154,fr15,fr159,fr47,fr54,fr171],[12,10354392,2381688,163799448,126164520,22418440,31245028,14103912,2980164,23635284,54319008,2839937,3480540,5725200,73265408,70072176,101317204]⟩]
private theorem frk1:FQ.allOk 16 frc1=true:=by decide +kernel
private noncomputable def frc2:List FQ.C:=[⟨[fr70,fr54,fr87,fr199],[0,2,1,1]⟩,⟨[fr70,fr36,fr2,fr21,fr4,fr13,fr6,fr91,fr92,fr153,fr200,fr14,fr107,fr201,fr47,fr54,fr202],[12,62482244,126164520,22418440,31245028,14103912,2980164,47416080,3451464,5725200,2839937,2381688,3480540,101317204,73265408,22801608,23635284]⟩,⟨[fr70,fr2,fr19,fr3,fr13,fr6,fr7,fr174,fr91,fr92,fr153,fr200,fr14,fr107,fr201,fr54,fr203],[4,39112644,58898272,2942196,4701304,993388,7878428,31245028,15805360,1150488,1908400,(-4260859),793896,1160180,54599816,23357392,62487452]⟩,⟨[fr70,fr36,fr21,fr4,fr13,fr6,fr7,fr91,fr92,fr153,fr200,fr14,fr107,fr201,fr47,fr54,fr127],[12,62482244,22418440,31245028,14103912,2980164,23635284,47416080,3451464,5725200,2839937,2381688,3480540,101317204,73265408,70072176,126164520]⟩,⟨[fr70,fr36,fr2,fr21,fr4,fr13,fr6,fr59,fr91,fr92,fr153,fr200,fr14,fr107,fr47,fr87,fr210],[12,62482244,126164520,22418440,31245028,14103912,2980164,70072176,47416080,3451464,5725200,2839937,2381688,3480540,73265408,23635284,101317204]⟩,⟨[fr212,fr18,fr19,fr20,fr21,fr4,fr22,fr23,fr24,fr25],[0,1,51,43,2,2,1,4,(-1),1]⟩,⟨[fr212,fr1,fr26,fr27,fr18,fr19,fr20,fr28,fr3,fr5,fr30,fr10,fr11,fr22,fr24,fr32,fr33],[18,270000000360,259456716,599296806,6270292347,34549664709,4728231799,3747946647,647281170,270000180000,283483051,4314912749,25544072096,1113123626,(-4126749433),837976590,165928115]⟩,⟨[fr212,fr1,fr26,fr27,fr19,fr3,fr5,fr125,fr31,fr10,fr11,fr22,fr23,fr24,fr32,fr35,fr33],[54,810000001080,778370148,1797890418,20839830389,1941843510,810000540000,4440246717,20988288621,12944738247,31825837807,6741167490,44806378481,(-13514180503),2513929770,283483051,497784345]⟩,⟨[fr212,fr1,fr26,fr27,fr2,fr3,fr5,fr37,fr7,fr8,fr71,fr31,fr10,fr24,fr32,fr35,fr38],[1,15000000020,14414262,33294267,827895288,35960065,15000010000,1175222407,165928115,80534867,8263571,1008766807,321944166,(-513822455),46554255,8322429,1300058842]⟩,⟨[fr212,fr1,fr26,fr27,fr2,fr19,fr3,fr5,fr37,fr39,fr10,fr11,fr23,fr24,fr32,fr40,fr41],[2,30000000040,28828524,66588534,137602702,1418436442,71920130,30000020000,249672870,427074444,144542592,2475267209,624196215,(-460839779),93108510,95218214,24967287]⟩,⟨[fr212,fr1,fr26,fr27,fr2,fr19,fr3,fr5,fr7,fr39,fr10,fr11,fr22,fr24,fr32,fr43,fr44],[2,30000000040,28828524,66588534,137574622,1917782182,71920130,30000020000,29632261,302223969,269393067,2350416734,28080,(-460839779),93108510,374495265,24967287]⟩,⟨[fr212,fr1,fr26,fr27,fr3,fr5,fr37,fr39,fr31,fr24,fr32,fr40,fr45,fr46,fr47,fr48,fr49],[174,2610000003480,2508081588,5793202458,6257051310,2610001740000,315752308726,49730682132,214239274192,(-67461417763),8100440370,20859190122,4908989668,5473671398,74760581348,155215300332,76966864714]⟩,⟨[fr212,fr1,fr26,fr27,fr36,fr2,fr3,fr5,fr37,fr39,fr11,fr24,fr32,fr40,fr45,fr47,fr50],[2,30000000040,28828524,66588534,2516420817,65331406,71920130,30000020000,2319327126,571617036,103388984,(-460839779),93108510,239760806,24967287,3115059452,321944166]⟩,⟨[fr212,fr1,fr26,fr27,fr36,fr3,fr5,fr37,fr7,fr39,fr9,fr31,fr24,fr32,fr45,fr47,fr51],[2,30000000040,28828524,66588534,1615919725,71920130,30000020000,1997382960,133877852,197978378,747277316,256612760,(-460839779),93108510,24967287,3065224660,103388984]⟩,⟨[fr212,fr1,fr26,fr27,fr2,fr3,fr5,fr7,fr24,fr32,fr45,fr46,fr52,fr53,fr54,fr55,fr56],[30,450000000600,432427860,998828010,36235128408,1078801950,450000300000,4977843450,(-7171069145),1396627650,400356551,51694492,49827561300,32028524080,17148511080,39167910785,73198428220]⟩,⟨[fr212,fr1,fr26,fr27,fr2,fr19,fr3,fr5,fr37,fr7,fr8,fr10,fr11,fr24,fr32,fr45,fr57],[10,150000000200,144142620,332942670,9676178798,10837265900,359600650,150000100000,74880,1659281150,5716132920,5716151640,8007074860,(-1055843905),465542550,936,249670998]⟩,⟨[fr212,fr1,fr26,fr27,fr36,fr2,fr3,fr5,fr37,fr7,fr8,fr31,fr10,fr11,fr24,fr32,fr58],[2,30000000040,28828524,66588534,544595437,966194010,71920130,30000020000,1747710090,331856230,144542592,828591308,643888332,602734724,(-460839779),93108510,24967287]⟩,⟨[fr212,fr1,fr26,fr27,fr19,fr3,fr30,fr59,fr60,fr31,fr10,fr11,fr22,fr23,fr24,fr16,fr17],[24,360000000480,345942288,799062408,8993509856,863041560,101430543,8589424488,165928115,16813089682,3560260878,12460973729,101430543,17726133049,(-4396145144),360000240000,1117302120]⟩,⟨[fr212,fr18,fr19,fr20,fr21,fr4,fr22,fr23,fr61,fr25],[0,1,51,43,2,2,1,4,1,1]⟩,⟨[fr212,fr1,fr26,fr27,fr19,fr3,fr5,fr30,fr125,fr31,fr10,fr11,fr22,fr23,fr61,fr62,fr33],[18,270000000360,259456716,599296806,5056723123,647281170,270000180000,283483051,3747946647,4728231799,4314912749,10797601303,1113123626,14746470793,4126749433,837976590,165928115]⟩,⟨[fr212,fr1,fr26,fr27,fr19,fr3,fr5,fr7,fr125,fr31,fr10,fr11,fr22,fr23,fr61,fr62,fr35],[2,30000000040,28828524,66588534,1245047972,71920130,30000020000,331856230,72271296,611415908,571617036,1406117706,249672870,694654238,377615489,93108510,16644858]⟩,⟨[fr215,fr66,fr67,fr2,fr21,fr4,fr13,fr6,fr7,fr39,fr71,fr63,fr72,fr16,fr102,fr73,fr74],[2,28828524,66588534,1685020614,312404398,384324528,30000020000,49934574,274029299,57826931,579127590,448452620,30000000040,32181402478,1205411718,93108510,1527558600]⟩,⟨[fr215,fr66,fr67,fr18,fr2,fr21,fr4,fr13,fr6,fr39,fr71,fr72,fr16,fr102,fr103,fr79,fr80],[6,86485572,199765602,1494992546,8142745096,1385665814,1601426204,90000060000,149803722,995568690,1438564836,90000000120,92409984254,2121242608,5031128420,167212375,279325530]⟩,⟨[fr215,fr67,fr18,fr2,fr21,fr4,fr13,fr6,fr39,fr71,fr72,fr16,fr102,fr81,fr14,fr80,fr74],[6,199765602,1494992546,3111616676,1385665814,1601426204,90000060000,149803722,995568690,1438564836,90000000120,97441112674,2121242608,167212375,86485572,279325530,5031128420]⟩,⟨[fr215,fr1,fr18,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr216,fr126,fr137,fr84,fr121,fr122,fr119],[3,45000000060,1808117577,1385138895,525620532,633500727,45000030000,74901861,497784345,1536373590,1625612349,167212375,889951861,1310572143,43242786,99882801,139662765]⟩,⟨[fr215,fr1,fr18,fr2,fr21,fr4,fr13,fr6,fr7,fr102,fr84,fr152,fr14,fr107,fr153,fr220,fr54],[6,90000000120,5087556130,9581309932,1385665814,1601426204,90000060000,149803722,995568690,3559807444,2621144286,167212375,86485572,199765602,279325530,5031128420,3429702216]⟩,⟨[fr215,fr1,fr66,fr18,fr2,fr21,fr4,fr13,fr6,fr102,fr84,fr154,fr15,fr159,fr165,fr54,fr87],[6,90000000120,86485572,5087556130,9581309932,1385665814,1601426204,90000060000,149803722,3559807444,2621144286,167212375,199765602,279325530,5031128420,3429702216,995568690]⟩,⟨[fr215,fr87,fr40],[0,1,1]⟩,⟨[fr215,fr8,fr222,fr233],[0,2,1,1]⟩,⟨[fr215,fr8,fr222,fr233],[0,2,1,1]⟩,⟨[fr215,fr87,fr40],[0,1,1]⟩,⟨[fr215,fr19,fr102,fr229,fr84,fr176,fr180,fr237,fr238],[0,20,20,4,16,5,20,4,12]⟩,⟨[fr215,fr54,fr244,fr245],[0,2,1,1]⟩,⟨[fr215,fr54,fr244,fr245],[0,2,1,1]⟩,⟨[fr215,fr1,fr66,fr67,fr13,fr102,fr84,fr80,fr188,fr248,fr226,fr47,fr54,fr228,fr249,fr183,fr127],[1,15000000020,14414262,33294267,15000010000,602705859,436857381,46554255,94594821,165928115,571617036,1058212851,571617036,800713102,24967287,35960065,2407002709]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr84,fr80,fr188,fr248,fr223,fr226,fr47,fr54,fr228,fr249,fr184],[1,15000000020,14414262,33294267,1804296850,15000010000,436857381,46554255,94594821,165928115,602705859,1174322895,1660918710,571617036,800713102,24967287,1768336785]⟩]
private theorem frk2:FQ.allOk 16 frc2=true:=by decide +kernel
private noncomputable def frc3:List FQ.C:=[⟨[fr215,fr248,fr40],[0,1,1]⟩,⟨[fr215,fr1,fr66,fr67,fr19,fr3,fr13,fr102,fr229,fr84,fr176,fr80,fr248,fr230,fr54,fr250,fr180],[1,15000000020,14414262,33294267,3927393705,35960065,15000010000,5588312415,1471329840,6322176741,1744567479,46554255,165928115,2042946876,571617036,24967287,6555936098]⟩,⟨[fr215,fr54,fr244,fr245],[0,2,1,1]⟩,⟨[fr215,fr59,fr248,fr232],[0,2,1,1]⟩,⟨[fr215,fr248,fr40],[0,1,1]⟩,⟨[fr215,fr40,fr87],[0,1,1]⟩]
private theorem frk3:FQ.allOk 16 frc3=true:=by decide +kernel
private noncomputable def frc4:List FQ.C:=[⟨[fr70,fr66,fr67,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr72,fr16,fr77,fr73,fr78],[60,11908440,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,51771960,388080144,36232287,28626000,303951612]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr72,fr16,fr79,fr80,fr78],[60,11908440,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,51771960,388080144,64858287,28626000,303951612]⟩,⟨[fr70,fr1,fr67,fr36,fr2,fr21,fr13,fr6,fr59,fr16,fr82,fr81,fr14,fr80,fr78,fr47,fr87,fr88],[28,24160248,8121260,296351264,169709284,65252076,32909128,6953716,163501744,122604840,85847448,13097711,5557272,13358800,124674596,119183088,55148996,124674596]⟩,⟨[fr70,fr67,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr81,fr14,fr80,fr78,fr89,fr90],[60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,(-388080144),(-51771960)]⟩,⟨[fr70,fr67,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr81,fr14,fr80,fr78,fr91,fr92],[60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,(-370822824),17257320]⟩,⟨[fr70,fr67,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr81,fr14,fr80,fr78,fr93,fr94],[60,17402700,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,64858287,11908440,28626000,303951612,336308184,51771960]⟩,⟨[fr70,fr16,fr81,fr78,fr95,fr96,fr97],[0,12,1,6,(-6),2,10]⟩,⟨[fr70,fr67,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr81,fr14,fr80,fr78,fr52,fr95,fr54,fr89,fr90],[20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,(-12980592),(-101317204),116786960,(-129360048),(-17257320)]⟩,⟨[fr70,fr67,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr81,fr14,fr80,fr78,fr52,fr95,fr54,fr91,fr92],[20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,(-12980592),(-101317204),116786960,(-123607608),5752440]⟩,⟨[fr70,fr67,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr81,fr14,fr80,fr78,fr52,fr95,fr54,fr93,fr94],[20,5800900,272999080,108956996,71136468,85847448,23506520,4966940,39392140,21619429,3969480,9542000,101317204,(-12980592),(-101317204),116786960,112102728,17257320]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr3,fr13,fr7,fr101,fr71,fr76,fr72,fr102,fr103,fr83,fr104,fr105,fr80],[4,793896,1160180,93588684,84273868,2942196,4701304,7878428,993388,20377228,993388,3451464,44711224,14654872,4728968,43165684,6247635,1908400]⟩,⟨[fr70,fr1,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr71,fr16,fr106,fr14,fr107,fr111,fr109,fr112],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,1190844,1740270,25329301,2862600,25329301]⟩,⟨[fr70,fr1,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr71,fr16,fr106,fr116,fr114,fr15,fr115,fr112],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301]⟩,⟨[fr70,fr1,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr71,fr16,fr106,fr120,fr114,fr118,fr119,fr112],[6,5177196,81899724,12423658,11209220,15622514,7051956,1490082,11817642,1596616,36632704,74157700,5679874,25329301,1190844,1740270,2862600,25329301]⟩,⟨[fr70,fr36,fr2,fr21,fr4,fr13,fr6,fr7,fr39,fr9,fr72,fr106,fr137,fr138,fr139,fr135,fr140,fr112],[6,66870102,30740010,11209220,15622514,7051956,1490082,1814409,10003233,15029622,5177196,5679874,18316352,1190844,1740270,12642948,2862600,8656314]⟩,⟨[fr70,fr19,fr20,fr75,fr21,fr4,fr16,fr141,fr142,fr143],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr70,fr19,fr20,fr75,fr21,fr4,fr16,fr141,fr142,fr144],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr70,fr19,fr20,fr75,fr21,fr4,fr16,fr142,fr81,fr145],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr70,fr19,fr20,fr21,fr4,fr16,fr141,fr142,fr81,fr88],[0,14,6,2,2,2,5,(-1),1,1]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr2,fr19,fr21,fr13,fr6,fr7,fr39,fr76,fr16,fr149,fr142,fr150,fr151],[20,17257320,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,112102728,85847448,(-101317204),21619429,9542000]⟩,⟨[fr70,fr1,fr36,fr2,fr19,fr21,fr13,fr6,fr7,fr39,fr76,fr16,fr149,fr142,fr152,fr14,fr107,fr153],[20,17257320,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,112102728,85847448,(-101317204),21619429,3969480,5800900,9542000]⟩,⟨[fr70,fr19,fr75,fr21,fr4,fr16,fr142,fr154,fr155,fr124],[0,8,6,2,2,12,(-6),1,10,6]⟩,⟨[fr70,fr19,fr20,fr75,fr21,fr4,fr16,fr142,fr154,fr156],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr70,fr19,fr20,fr21,fr4,fr16,fr142,fr154,fr155,fr88],[0,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fr70,fr1,fr66,fr2,fr3,fr13,fr6,fr7,fr142,fr84,fr154,fr15,fr159,fr163,fr47,fr54,fr166,fr165],[4,3451464,793896,70357672,2942196,4701304,993388,7878428,31245028,80596392,(-4260859),1160180,1908400,31247632,66081840,23357392,31245028,54599816]⟩,⟨[fr70,fr1,fr66,fr36,fr2,fr19,fr21,fr4,fr13,fr7,fr101,fr16,fr142,fr154,fr15,fr159,fr54,fr172],[4,3451464,793896,266174716,332544,167288128,81971332,84913528,4701304,7878428,993388,192475176,(-105290756),36209129,1160180,1908400,23357392,106284144]⟩,⟨[fr70,fr1,fr66,fr36,fr2,fr19,fr21,fr4,fr13,fr6,fr59,fr16,fr142,fr154,fr15,fr159,fr87,fr88],[20,17257320,3969480,272999080,108956996,12980592,71136468,85847448,23506520,4966940,116786960,112102728,(-101317204),21619429,5800900,9542000,39392140,101317204]⟩,⟨[fr70,fr16,fr142,fr154,fr95,fr96,fr170],[0,12,(-6),1,(-6),2,10]⟩,⟨[fr70,fr1,fr66,fr36,fr2,fr3,fr13,fr6,fr7,fr142,fr84,fr154,fr15,fr159,fr52,fr95,fr54,fr171],[4,3451464,793896,54599816,70357672,2942196,4701304,993388,7878428,31245028,80596392,(-4260859),1160180,1908400,66081840,31245028,23357392,85847448]⟩,⟨[fr70,fr1,fr67,fr36,fr3,fr13,fr7,fr101,fr39,fr76,fr102,fr173,fr142,fr174,fr84,fr175,fr14,fr159],[12,10354392,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,101882696,(-18742905),2381688,5725200]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr3,fr13,fr101,fr71,fr76,fr102,fr173,fr142,fr174,fr84,fr176,fr80,fr177],[324,279568584,64305576,93974580,3696416070,238317876,380805624,45011502,655204074,294071806,966341656,1470234550,4338907976,859252876,4263490968,789681843,154580400,35452926]⟩,⟨[fr70,fr36,fr19,fr20,fr75,fr16,fr173,fr178],[0,5,3,3,3,4,1,6]⟩,⟨[fr70,fr75,fr173,fr142,fr84,fr176,fr179,fr180,fr124],[0,4,8,28,24,9,8,36,24]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr13,fr39,fr142,fr84,fr176,fr80,fr40,fr179,fr181,fr182,fr47,fr183,fr127],[4,3451464,793896,1160180,41176304,4701304,11678696,28039864,74186064,9227799,1908400,3800268,23072924,496694,36496436,66081840,2942196,52438720]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr3,fr13,fr39,fr142,fr84,fr176,fr80,fr40,fr179,fr181,fr182,fr47,fr184],[4,3451464,793896,1160180,41176304,52438720,4701304,11678696,28039864,74186064,9227799,1908400,3800268,23072924,496694,36496436,66081840,49496524]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr2,fr75,fr3,fr13,fr39,fr142,fr84,fr80,fr40,fr185,fr181,fr47,fr186],[6,5177196,1190844,1740270,50006908,42351970,18040838,4413294,7051956,17518044,5355980,37871464,2862600,5700402,15946408,745041,83176352,55366794]⟩]
private theorem frk4:FQ.allOk 17 frc4=true:=by decide +kernel
private noncomputable def frc5:List FQ.C:=[⟨[fr70,fr1,fr66,fr67,fr36,fr2,fr3,fr13,fr7,fr142,fr174,fr84,fr176,fr80,fr181,fr52,fr95,fr54],[12,10354392,2381688,3480540,163799448,42774364,8826588,14103912,23635284,47623156,105715208,149565320,27683397,5725200,1490082,(-224615312),32722336,70072176]⟩,⟨[fr70,fr36,fr173,fr142,fr84,fr176,fr187,fr47,fr180],[0,14,4,12,8,3,6,6,12]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr2,fr75,fr3,fr13,fr39,fr142,fr84,fr80,fr188,fr40,fr189,fr47,fr186],[4,3451464,793896,1160180,74467576,69364284,1744816,2942196,4701304,11678696,(-6711756),4682824,1908400,7711807,3800268,496694,76015720,67758424]⟩,⟨[fr70,fr36,fr2,fr174,fr172,fr52,fr95],[0,2,1,1,1,(-3),1]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr3,fr13,fr39,fr102,fr173,fr142,fr84,fr176,fr80,fr40,fr190,fr191,fr192],[12,10354392,2381688,3480540,78439592,8826588,14103912,35036088,195395548,112728392,312815460,229036360,42584217,5725200,11400804,40270536,2849972,2980164]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr3,fr13,fr39,fr102,fr173,fr142,fr84,fr176,fr80,fr40,fr190,fr191,fr192],[12,10354392,2381688,3480540,78439592,8826588,14103912,35036088,195395548,112728392,312815460,229036360,42584217,5725200,11400804,40270536,2849972,2980164]⟩,⟨[fr70,fr1,fr66,fr67,fr36,fr3,fr13,fr7,fr101,fr39,fr76,fr102,fr173,fr142,fr174,fr84,fr80,fr193],[12,10354392,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,101882696,5725200,18742905]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr19,fr21,fr13,fr6,fr7,fr39,fr76,fr149,fr142,fr89,fr90,fr153,fr194],[20,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,(-101317204),(-129360048),(-17257320),9542000,21619429]⟩,⟨[fr70,fr67,fr36,fr2,fr19,fr21,fr13,fr6,fr7,fr39,fr76,fr149,fr142,fr89,fr90,fr153,fr195,fr14],[20,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,(-101317204),(-129360048),(-17257320),9542000,21619429,3969480]⟩,⟨[fr70,fr66,fr67,fr36,fr3,fr13,fr7,fr101,fr39,fr76,fr102,fr173,fr142,fr174,fr89,fr90,fr153,fr196],[12,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,91528304,(-10354392),5725200,18742905]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr19,fr21,fr13,fr6,fr7,fr39,fr76,fr149,fr142,fr91,fr92,fr153,fr197],[20,3969480,5800900,187151632,23109548,28450348,156983916,23506520,4966940,4203294,35188846,15469756,85847448,(-101317204),(-123607608),5752440,9542000,21619429]⟩,⟨[fr70,fr36,fr19,fr20,fr75,fr173,fr91,fr198],[0,5,3,3,3,1,(-4),6]⟩,⟨[fr70,fr2,fr21,fr4,fr13,fr6,fr142,fr91,fr92,fr153,fr200,fr14,fr107,fr201,fr47,fr54,fr166,fr87],[20,272756444,16536652,31247632,23506520,4966940,62482244,203991288,5752440,9542000,(-5680479),3969480,5800900,272999080,205418672,116786960,62482244,39392140]⟩,⟨[fr70,fr36,fr2,fr3,fr13,fr6,fr7,fr142,fr91,fr92,fr153,fr200,fr14,fr107,fr47,fr54,fr166,fr204],[4,54599816,70357672,2942196,4701304,993388,7878428,31245028,78295416,1150488,1908400,(-4260859),793896,1160180,66081840,23357392,31245028,85847448]⟩,⟨[fr70,fr2,fr3,fr13,fr6,fr7,fr142,fr91,fr92,fr153,fr200,fr14,fr107,fr201,fr47,fr54,fr172,fr205],[4,70362880,2942196,4701304,993388,7878428,(-2604),15800152,1150488,1908400,(-4260859),793896,1160180,54605024,66084444,23357392,2604,31250236]⟩,⟨[fr70,fr19,fr21,fr4,fr142,fr91,fr200,fr201,fr166,fr187,fr206],[0,5,2,2,13,26,1,9,13,3,19]⟩,⟨[fr70,fr19,fr102,fr173,fr142,fr166,fr190],[0,3,3,1,2,1,2]⟩,⟨[fr70,fr19,fr102,fr173,fr142,fr166,fr190],[0,3,3,1,2,1,2]⟩,⟨[fr70,fr2,fr3,fr4,fr13,fr6,fr7,fr142,fr91,fr92,fr153,fr200,fr14,fr107,fr47,fr54,fr168,fr185],[20,70893832,10763256,3947724,23506520,4966940,39392140,7882428,94791656,5752440,9542000,(-19330433),3969480,5800900,178118764,116786960,128617112,136499540]⟩,⟨[fr70,fr19,fr21,fr4,fr142,fr91,fr200,fr168,fr207,fr124],[0,32,8,8,(-4),(-8),(-1),4,20,24]⟩,⟨[fr70,fr36,fr2,fr3,fr13,fr6,fr7,fr142,fr91,fr92,fr153,fr200,fr14,fr107,fr47,fr54,fr168,fr208],[1,13649954,17589418,735549,1175326,248347,1969607,(-2919674),(-1888008),287622,477100,1617518,198474,290045,16520460,5839348,2919674,10730931]⟩,⟨[fr70,fr36,fr19,fr20,fr173,fr91,fr88,fr209],[0,5,3,3,1,(-4),3,6]⟩,⟨[fr70,fr36,fr20,fr142,fr174,fr91,fr52,fr95,fr209],[0,3,1,(-1),1,(-2),(-5),(-1),3]⟩,⟨[fr70,fr2,fr3,fr13,fr7,fr101,fr102,fr142,fr91,fr92,fr153,fr200,fr14,fr107,fr52,fr95,fr54,fr210],[4,91671424,2942196,4701304,7878428,993388,52108780,43165684,102136728,1150488,1908400,(-6247635),793896,1160180,13973060,42172296,23357392,105715208]⟩,⟨[fr70,fr66,fr67,fr36,fr3,fr13,fr7,fr101,fr39,fr76,fr102,fr173,fr142,fr174,fr91,fr92,fr153,fr211],[12,2381688,3480540,147846560,8826588,14103912,5106903,2980164,18528381,11005138,18834094,31806818,87395480,42101572,94979768,3451464,5725200,18742905]⟩,⟨[fr70,fr66,fr67,fr36,fr2,fr21,fr13,fr6,fr7,fr39,fr76,fr72,fr173,fr149,fr142,fr174,fr94,fr153],[42,8335908,12181890,445017724,221598150,148063020,49363692,10430574,21629574,61093920,41021592,6721876,38802305,89478039,(-14092716),73731393,29518496,20038200]⟩,⟨[fr212,fr1,fr26,fr27,fr36,fr19,fr3,fr5,fr7,fr213,fr8,fr214,fr31,fr10,fr11,fr24,fr32,fr42],[2,30000000040,28828524,66588534,262425097,1280861820,71920130,30000020000,331856230,749018610,1143234072,749018610,112070168,1143234072,1102080464,(-460839779),93108510,24967287]⟩,⟨[fr215,fr66,fr67,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr72,fr16,fr77,fr73,fr78],[2,28828524,66588534,1205411718,1000941812,536109788,625147660,797297166,869217296,30000020000,49934574,331856230,381078024,30000000040,31138736646,130333229,93108510,1006225684]⟩,⟨[fr215,fr67,fr18,fr2,fr21,fr4,fr13,fr6,fr7,fr8,fr76,fr72,fr16,fr103,fr81,fr14,fr80,fr78],[14,466119738,8437882026,10490365028,4419822714,4923263624,210000140000,349542018,2322993610,2676783828,3559807444,210000000280,216809899074,5806287240,983463449,201799668,651759570,3559807444]⟩,⟨[fr215,fr66,fr67,fr2,fr20,fr3,fr13,fr101,fr39,fr71,fr76,fr72,fr16,fr102,fr83,fr104,fr105,fr80],[2,28828524,66588534,4930886732,743342888,71920130,30000020000,49934574,331856230,329717890,49934574,30000000040,29126285278,2198842068,943495776,2200641092,311036057,93108510]⟩,⟨[fr215,fr1,fr18,fr2,fr21,fr4,fr13,fr6,fr39,fr71,fr16,fr102,fr126,fr14,fr107,fr111,fr109,fr112],[3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,43242786,99882801,1257782105,139662765,1257782105]⟩,⟨[fr215,fr1,fr18,fr2,fr21,fr4,fr13,fr6,fr39,fr71,fr16,fr102,fr126,fr116,fr114,fr15,fr115,fr112],[3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,1257782105,43242786,99882801,139662765,1257782105]⟩,⟨[fr215,fr1,fr18,fr2,fr21,fr4,fr13,fr6,fr39,fr71,fr16,fr102,fr126,fr120,fr114,fr118,fr119,fr112],[3,45000000060,747496273,1555808338,525620532,633500727,45000030000,74901861,497784345,719282418,3720556277,1060621304,167212375,1257782105,43242786,99882801,139662765,1257782105]⟩,⟨[fr215,fr18,fr2,fr3,fr13,fr6,fr7,fr63,fr216,fr72,fr102,fr126,fr137,fr138,fr139,fr135,fr140,fr112],[1,129228415,1084825440,35960065,15000010000,24967287,165928115,422333818,74641609,15000000020,473477444,126126428,341467777,14414262,33294267,15126410795,46554255,140817039]⟩,⟨[fr215,fr19,fr20,fr75,fr21,fr4,fr16,fr141,fr142,fr143],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fr215,fr19,fr20,fr75,fr21,fr4,fr16,fr141,fr142,fr144],[0,14,6,1,2,2,2,5,(-1),1]⟩]
private theorem frk5:FQ.allOk 17 frc5=true:=by decide +kernel
private noncomputable def frc6:List FQ.C:=[⟨[fr215,fr1,fr67,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr102,fr141,fr142,fr81,fr14,fr80],[6,90000000120,199765602,14049978638,2978619745,4598245028,4814005418,90000060000,149803722,995568690,1143234072,5622563348,3616235154,5515883825,(-4121853817),1773501982,86485572,279325530]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr142,fr150,fr151],[2,30000000040,28828524,66588534,1205411718,1000941812,536109788,625147660,797297166,869217296,30000020000,49934574,331856230,381078024,1138736606,(-1006225684),223441739,93108510]⟩,⟨[fr215,fr19,fr20,fr75,fr21,fr4,fr16,fr142,fr152,fr217],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fr215,fr1,fr2,fr19,fr21,fr13,fr6,fr39,fr76,fr16,fr149,fr142,fr152,fr14,fr107,fr153,fr218,fr219],[6,90000000120,258180652,1081609800,5068039834,90000060000,149803722,995568690,479521612,3621699162,2641900112,(-3121421724),687449329,86485572,199765602,279325530,6258135266,6086894146]⟩,⟨[fr215,fr1,fr18,fr2,fr19,fr21,fr4,fr13,fr6,fr59,fr16,fr142,fr152,fr14,fr107,fr153,fr87,fr88],[2,30000000040,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,1143234072,1138736606,(-1006225684),223441739,28828524,66588534,93108510,331856230,1006225684]⟩,⟨[fr215,fr19,fr20,fr75,fr21,fr4,fr16,fr142,fr154,fr158],[0,56,24,4,8,8,8,(-4),(-1),20]⟩,⟨[fr215,fr1,fr66,fr19,fr75,fr21,fr13,fr6,fr7,fr76,fr16,fr149,fr142,fr154,fr15,fr159,fr164,fr160],[8,120000000160,115314096,2671337216,3172979484,6929506880,120000080000,199738296,1327424920,1524312096,13116911512,3608593700,(-8305885280),1931081463,266354136,372434040,8430240572,3885808996]⟩,⟨[fr215,fr1,fr66,fr18,fr2,fr3,fr13,fr6,fr7,fr102,fr142,fr84,fr154,fr15,fr159,fr165,fr54,fr166],[2,30000000040,28828524,2229660778,6858510990,71920130,30000020000,49934574,331856230,3321837420,1601426204,4076567170,(-211166909),66588534,93108510,4346086480,1143234072,1601426204]⟩,⟨[fr215,fr1,fr66,fr18,fr2,fr19,fr21,fr4,fr13,fr6,fr7,fr16,fr142,fr154,fr15,fr159,fr54,fr168],[2,30000000040,28828524,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,331856230,1138736606,(-1006225684),223441739,66588534,93108510,1143234072,1006225684]⟩,⟨[fr215,fr1,fr66,fr36,fr19,fr21,fr4,fr13,fr7,fr101,fr16,fr102,fr142,fr154,fr15,fr159,fr54,fr172],[1,15000000020,14414262,4698170450,4218595683,2082758118,2118718183,15000010000,165928115,24967287,4794009335,45042306,(-2615433358),903841063,33294267,46554255,571617036,2640400645]⟩,⟨[fr215,fr1,fr66,fr18,fr2,fr19,fr21,fr4,fr13,fr6,fr59,fr16,fr142,fr154,fr15,fr159,fr87,fr88],[2,30000000040,28828524,1205411718,1000941812,155031764,797297166,869217296,30000020000,49934574,1143234072,1138736606,(-1006225684),223441739,66588534,93108510,331856230,1006225684]⟩,⟨[fr215,fr1,fr67,fr18,fr3,fr13,fr7,fr101,fr39,fr76,fr102,fr173,fr142,fr174,fr84,fr175,fr14,fr159],[12,180000000240,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,(-1866216342),172971144,558651060]⟩,⟨[fr215,fr19,fr20,fr75,fr16,fr102,fr173,fr221],[0,3,2,3,4,1,1,6]⟩,⟨[fr215,fr19,fr20,fr8,fr102,fr173,fr142,fr84,fr176,fr177,fr222,fr223,fr224],[0,165,125,30,40,55,180,140,30,3,54,30,3]⟩,⟨[fr215,fr19,fr20,fr102,fr173,fr142,fr84,fr176,fr225],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr215,fr8,fr173,fr142,fr84,fr176,fr177,fr222,fr223,fr226,fr124,fr227],[0,30,55,180,140,30,3,54,70,40,165,3]⟩,⟨[fr215,fr173,fr142,fr84,fr176,fr223,fr226,fr124,fr180],[0,4,12,8,3,4,4,12,12]⟩,⟨[fr215,fr1,fr66,fr67,fr2,fr75,fr13,fr84,fr80,fr188,fr177,fr222,fr223,fr226,fr47,fr54,fr183,fr186],[1,15000000020,14414262,33294267,1804296850,124836435,15000010000,436857381,46554255,219431256,24967287,283483051,727542294,799813590,1660918710,321944166,35960065,2298750322]⟩,⟨[fr215,fr1,fr66,fr67,fr13,fr102,fr142,fr84,fr80,fr188,fr177,fr222,fr226,fr47,fr54,fr228,fr183,fr127],[4,60000000080,57657048,133177068,60000040000,2910169176,499345740,2746121004,186217020,752888589,99869148,1133932204,1287776664,3733505664,1287776664,8695655548,143840260,10127356576]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr142,fr84,fr80,fr188,fr177,fr222,fr223,fr226,fr47,fr54,fr228,fr184],[4,60000000080,57657048,133177068,7217187400,60000040000,499345740,2746121004,186217020,752888589,99869148,1133932204,2910169176,4197945840,6643674840,1287776664,8695655548,7073347140]⟩,⟨[fr215,fr36,fr19,fr20,fr16,fr173,fr223,fr88],[0,5,3,3,4,1,6,3]⟩,⟨[fr215,fr19,fr20,fr102,fr142,fr229,fr84,fr176,fr177,fr230,fr54,fr231,fr232],[0,55,27,28,5,11,54,10,1,1,26,1,18]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr142,fr84,fr80,fr188,fr177,fr222,fr230,fr54,fr47,fr186],[4,60000000080,57657048,133177068,4197945840,7073347140,143840260,60000040000,499345740,2746121004,186217020,752888589,99869148,1133932204,1287776664,1287776664,6643674840,8695655548]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr71,fr102,fr142,fr229,fr84,fr176,fr80,fr177,fr222,fr128,fr237,fr239],[10,150000000200,144142620,332942670,359600650,150000100000,12553416080,4055771020,1248364350,4347827774,24256613606,3552563245,465542550,249672870,2834830510,9333974420,7567269434,11915307468]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr71,fr142,fr84,fr80,fr188,fr177,fr222,fr128,fr240,fr186],[10,150000000200,144142620,332942670,8885143770,17683367850,359600650,150000100000,16609187100,2858085180,10084744170,465542550,3089512095,571617036,8629825498,16609187100,321944166,39446068000]⟩,⟨[fr215,fr1,fr66,fr67,fr19,fr3,fr13,fr59,fr102,fr142,fr229,fr84,fr176,fr80,fr177,fr241,fr180,fr237],[54,810000001080,778370148,1797890418,32362244105,1941843510,810000540000,25889476494,122051854445,2488921725,43508408167,202601774692,47410698581,2513929770,497784345,850449153,146925394352,69397884661]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr71,fr142,fr84,fr80,fr188,fr177,fr222,fr128,fr88,fr186],[1,15000000020,14414262,33294267,727542294,1768336785,35960065,15000010000,1660918710,(-36135648),364586085,46554255,228465168,24967287,283483051,1338974544,160972083,2334885970]⟩,⟨[fr215,fr19,fr20,fr75,fr16,fr102,fr173,fr221],[0,3,2,3,4,1,1,6]⟩,⟨[fr215,fr19,fr20,fr102,fr173,fr142,fr84,fr176,fr225],[0,12,8,4,4,12,8,3,12]⟩,⟨[fr215,fr101,fr142,fr229,fr84,fr188,fr223,fr228,fr242,fr124],[0,3,3,1,10,1,5,28,3,98]⟩,⟨[fr215,fr1,fr66,fr67,fr13,fr102,fr142,fr84,fr80,fr188,fr177,fr226,fr47,fr54,fr228,fr183,fr127,fr243],[4,60000000080,57657048,133177068,60000040000,2910169176,499345740,2746121004,186217020,752888589,99869148,1287776664,3733505664,1287776664,8695655548,143840260,10127356576,1133932204]⟩,⟨[fr215,fr1,fr66,fr67,fr13,fr101,fr102,fr142,fr84,fr80,fr188,fr226,fr47,fr54,fr228,fr183,fr127,fr246],[4,60000000080,57657048,133177068,60000040000,99869148,2510692584,99869148,1947167820,186217020,453281145,2086729848,4132982256,959043224,4301413036,143840260,6631936396,663712460]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr142,fr84,fr80,fr188,fr177,fr223,fr226,fr47,fr54,fr228,fr184,fr243],[4,60000000080,57657048,133177068,7217187400,60000040000,499345740,2746121004,186217020,752888589,99869148,2910169176,4197945840,6643674840,1287776664,8695655548,7073347140,1133932204]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr101,fr142,fr84,fr80,fr188,fr223,fr226,fr47,fr54,fr228,fr184,fr246],[4,60000000080,57657048,133177068,4121243812,60000040000,99869148,99869148,1947167820,186217020,453281145,2510692584,4597422432,6643674840,959043224,4301413036,3977403552,663712460]⟩,⟨[fr215,fr8,fr173,fr142,fr84,fr176,fr177,fr223,fr226,fr124,fr243,fr247],[0,30,55,180,140,30,3,70,40,165,54,3]⟩,⟨[fr215,fr173,fr142,fr84,fr176,fr223,fr226,fr124,fr180],[0,4,12,8,3,4,4,12,12]⟩]
private theorem frk6:FQ.allOk 17 frc6=true:=by decide +kernel
private noncomputable def frc7:List FQ.C:=[⟨[fr215,fr1,fr66,fr67,fr2,fr75,fr13,fr84,fr80,fr188,fr177,fr223,fr226,fr47,fr54,fr183,fr243,fr186],[1,15000000020,14414262,33294267,1804296850,124836435,15000010000,436857381,46554255,219431256,24967287,727542294,799813590,1660918710,321944166,35960065,283483051,2298750322]⟩,⟨[fr215,fr173,fr142,fr84,fr176,fr223,fr226,fr124,fr180],[0,4,12,8,3,4,4,12,12]⟩,⟨[fr215,fr1,fr66,fr67,fr2,fr75,fr13,fr101,fr84,fr80,fr188,fr177,fr223,fr226,fr47,fr54,fr183,fr186],[18,270000000360,259456716,599296806,23689368719,1113123626,270000180000,283483051,7863432858,837976590,2815830404,165928115,11961829088,17798441232,29896536780,8629825498,647281170,27770319348]⟩,⟨[fr215,fr36,fr19,fr20,fr16,fr173,fr223,fr88],[0,5,3,3,4,1,6,3]⟩,⟨[fr215,fr1,fr66,fr67,fr19,fr3,fr13,fr101,fr102,fr142,fr229,fr84,fr176,fr80,fr248,fr54,fr180,fr237],[4,60000000080,57657048,133177068,192415168,143840260,60000040000,99869148,6836090008,99869148,2162698712,10597962668,2250092245,186217020,663712460,2286468144,6512080524,4249428560]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr101,fr102,fr142,fr84,fr80,fr188,fr177,fr230,fr47,fr54,fr231,fr186],[2304,34560000046080,33210459648,76709991168,82851989760,34560023040000,208552934660,2390893021820,314746928260,1636013262344,107261003520,454006663779,21238798720,687511794424,1435863686020,1104617663744,172267104132,5307059197868]⟩,⟨[fr215,fr1,fr66,fr67,fr19,fr3,fr13,fr101,fr59,fr102,fr142,fr229,fr84,fr176,fr80,fr233,fr180,fr237],[4,60000000080,57657048,133177068,192415168,143840260,60000040000,99869148,959043224,6836090008,99869148,2162698712,10597962668,2250092245,186217020,663712460,6512080524,4249428560]⟩,⟨[fr215,fr16,fr142,fr188,fr88,fr186,fr236],[0,8,(-4),1,4,4,8]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr101,fr59,fr142,fr84,fr80,fr188,fr47,fr233,fr186,fr237],[4,60000000080,57657048,133177068,2510692584,3977403552,143840260,60000040000,99869148,959043224,99869148,1947167820,186217020,453281145,6643674840,663712460,4301413036,2086729848]⟩,⟨[fr215,fr19,fr20,fr75,fr16,fr173,fr142,fr179,fr221],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fr215,fr1,fr66,fr67,fr75,fr3,fr13,fr39,fr142,fr84,fr176,fr80,fr40,fr185,fr181,fr223,fr226,fr47],[2,30000000040,28828524,66588534,137602702,71920130,30000020000,571617036,1356093926,3585902614,460839779,93108510,239760806,1244023758,24967287,3693459234,5306165920,2077813662]⟩,⟨[fr215,fr36,fr20,fr16,fr142,fr174,fr223,fr52,fr95],[0,3,1,2,(-1),1,3,(-5),(-1)]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr39,fr142,fr84,fr176,fr80,fr40,fr181,fr230,fr47,fr166],[2,30000000040,28828524,66588534,6550189678,2488047516,71920130,30000020000,571617036,2600117684,6073950130,460839779,93108510,239760806,24967287,5344777960,3321837420,2350444814]⟩,⟨[fr215,fr1,fr66,fr67,fr3,fr13,fr39,fr102,fr142,fr84,fr176,fr80,fr40,fr179,fr230,fr47,fr251,fr252],[62,930000001240,893684244,2064244554,2229524030,930000620000,17720128116,13954825890,98388598162,223862353946,35972770979,2886363810,7432584986,68962001362,45549063994,89022134130,2942659680,4337347566]⟩,⟨[fr215,fr1,fr66,fr67,fr2,fr3,fr13,fr39,fr142,fr84,fr176,fr80,fr40,fr179,fr230,fr47,fr168,fr253],[4,60000000080,57657048,133177068,7073347140,143840260,60000040000,1143234072,427103309,2601636142,422333818,186217020,479521612,2775749099,364925663,6643674840,2348645790,99869148]⟩,⟨[fr215,fr1,fr66,fr67,fr2,fr3,fr13,fr39,fr142,fr84,fr176,fr80,fr40,fr179,fr230,fr47,fr172,fr254],[2,30000000040,28828524,66588534,3720914216,71920130,30000020000,571617036,1424895277,3723505316,460839779,93108510,239760806,1791655757,1819110739,3938270770,117087610,24967287]⟩,⟨[fr215,fr1,fr66,fr67,fr2,fr3,fr13,fr7,fr102,fr142,fr84,fr176,fr80,fr181,fr230,fr52,fr95,fr54],[2,30000000040,28828524,66588534,9038237194,71920130,30000020000,331856230,6550189678,2600117684,6073950130,460839779,93108510,24967287,5344777960,(-3228352258),2350444814,1143234072]⟩,⟨[fr215,fr36,fr173,fr142,fr84,fr176,fr187,fr47,fr180],[0,14,4,12,8,3,6,6,12]⟩,⟨[fr215,fr1,fr66,fr67,fr2,fr75,fr3,fr13,fr39,fr142,fr84,fr80,fr188,fr40,fr172,fr189,fr47,fr186],[16,240000000320,230628192,532708272,29547673872,164729892,575361040,240000160000,4572936288,(-2988993804),1011730488,744868080,3466177305,1918086448,826880952,199738296,31396346232,28611582148]⟩,⟨[fr215,fr36,fr2,fr174,fr172,fr52,fr95],[0,2,1,1,1,(-3),1]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr39,fr102,fr173,fr142,fr84,fr176,fr80,fr40,fr190,fr192],[6,90000000120,86485572,199765602,7210141208,522841494,215760390,90000060000,1714851108,9965512260,5635604438,15724166928,11527060390,2131537947,279325530,719282418,1931664996,149803722]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr39,fr102,fr173,fr142,fr84,fr176,fr80,fr40,fr190,fr192],[6,90000000120,86485572,199765602,7210141208,522841494,215760390,90000060000,1714851108,9965512260,5635604438,15724166928,11527060390,2131537947,279325530,719282418,1931664996,149803722]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr3,fr13,fr7,fr101,fr39,fr76,fr102,fr173,fr142,fr174,fr84,fr80,fr193],[12,180000000240,172971144,399531204,8774732488,431520780,180000120000,81875691,299607444,1909261689,1013627018,1985655470,3228310206,8970911044,4232935508,10270869836,558651060,1866216342]⟩,⟨[fr215,fr66,fr67,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr173,fr174,fr89,fr90,fr153],[3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,307785785,501637125,(-44920571057),(-45000000060),139662765]⟩,⟨[fr215,fr66,fr67,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr173,fr174,fr91,fr92,fr153],[3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,307785785,501637125,(-29920571037),15000000020,139662765]⟩,⟨[fr215,fr66,fr67,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr72,fr173,fr174,fr94,fr153],[3,43242786,99882801,2115903362,2087393889,129412314,351740319,525620532,633500727,45000030000,74901861,497784345,571617036,79429003,307785785,501637125,44920571057,139662765]⟩]
private theorem frk7:FQ.allOk 17 frc7=true:=by decide +kernel
private noncomputable def frc8:List FQ.C:=[⟨[fr70,fr1,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr106,fr14,fr107,fr108,fr109,fr110],[60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,11908440,17402700,75987903,28626000,75987903]⟩,⟨[fr70,fr1,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr106,fr113,fr114,fr15,fr115,fr110],[60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,75987903,11908440,17402700,28626000,75987903]⟩,⟨[fr70,fr1,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr106,fr117,fr114,fr118,fr119,fr110],[60,51771960,818997240,326870988,155728736,187164652,213409404,257542344,70519560,14900820,118176420,116786960,336308184,259433148,75987903,11908440,17402700,28626000,75987903]⟩,⟨[fr70,fr36,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr72,fr126,fr107,fr133,fr134,fr135,fr136,fr110],[60,818997240,326870988,155728736,187164652,83692830,127825770,70519560,14900820,118176420,116786960,51771960,129716574,10575237,11908440,6827463,388080144,28626000,75987903]⟩,⟨[fr70,fr19,fr20,fr21,fr4,fr161,fr16,fr142,fr154,fr155,fr162],[0,14,6,2,2,6,12,(-6),1,10,6]⟩,⟨[fr70,fr167,fr168,fr169],[0,1,1,1]⟩,⟨[fr70,fr1,fr66,fr36,fr19,fr21,fr4,fr13,fr6,fr7,fr161,fr16,fr142,fr154,fr15,fr159,fr54,fr162,fr170],[12,10354392,2381688,163799448,94953952,64473280,73299868,14103912,2980164,23635284,126164520,198010032,(-126164520),23867357,3480540,5725200,70072176,126164520,108956996]⟩,⟨[fr70,fr167,fr168,fr169],[0,1,1,1]⟩,⟨[fr215,fr1,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr126,fr14,fr107,fr108,fr109,fr110],[2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,28828524,66588534,251556421,93108510,251556421]⟩,⟨[fr215,fr1,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr126,fr113,fr114,fr15,fr115,fr110],[2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,251556421,28828524,66588534,93108510,251556421]⟩,⟨[fr215,fr1,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr16,fr126,fr117,fr114,fr118,fr119,fr110],[2,30000000040,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,1138736606,446883478,251556421,28828524,66588534,93108510,251556421]⟩,⟨[fr215,fr18,fr2,fr19,fr75,fr21,fr4,fr13,fr6,fr7,fr76,fr72,fr126,fr107,fr133,fr134,fr135,fr136,fr110],[2,1205411718,1000941812,536109788,625147660,350413688,422333818,30000020000,49934574,331856230,381078024,30000000040,446883478,30077657,28828524,36510877,31138736646,93108510,251556421]⟩,⟨[fr215,fr19,fr167,fr102,fr173,fr142,fr84,fr176,fr230,fr180,fr234],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr215,fr1,fr66,fr67,fr19,fr3,fr13,fr161,fr102,fr142,fr229,fr84,fr176,fr80,fr177,fr54,fr180,fr235,fr232],[8,120000000160,115314096,266354136,5844343760,287680520,120000080000,4615615436,19131693440,(-3616923956),6655677544,22883721312,5659915893,372434040,199738296,7111282144,11271461188,4615615436,2267864408]⟩,⟨[fr215,fr19,fr167,fr102,fr173,fr142,fr84,fr176,fr230,fr180,fr234],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr215,fr19,fr161,fr16,fr102,fr173,fr230,fr235,fr236],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr215,fr19,fr167,fr102,fr173,fr142,fr84,fr176,fr230,fr180,fr234],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr215,fr19,fr161,fr16,fr102,fr173,fr230,fr235,fr236],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr215,fr19,fr167,fr102,fr173,fr142,fr84,fr176,fr230,fr180,fr234],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr215,fr19,fr161,fr16,fr102,fr173,fr230,fr235,fr236],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr101,fr167,fr142,fr84,fr176,fr80,fr177,fr230,fr47,fr54,fr169],[18,270000000360,259456716,599296806,73339079928,23042087549,647281170,270000180000,283483051,26657195722,27770319348,63404071554,4126749433,837976590,165928115,61377250840,29896536780,8629825498,26657195722]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr161,fr142,fr84,fr80,fr188,fr177,fr47,fr54,fr186,fr162,fr243],[1,15000000020,14414262,33294267,727542294,1768336785,35960065,15000010000,160972083,(-36135648),364586085,46554255,228465168,24967287,1660918710,321944166,2334885970,160972083,283483051]⟩,⟨[fr215,fr1,fr66,fr67,fr18,fr2,fr3,fr13,fr101,fr161,fr16,fr142,fr80,fr188,fr47,fr54,fr186,fr162,fr246],[1,15000000020,14414262,33294267,627673146,994350888,35960065,15000010000,24967287,260841231,34890507,(-235873944),46554255,178530594,1660918710,239760806,1336194490,260841231,165928115]⟩,⟨[fr215,fr19,fr167,fr102,fr173,fr142,fr84,fr176,fr230,fr180,fr234],[0,3,1,3,1,4,4,1,2,4,1]⟩,⟨[fr215,fr19,fr161,fr16,fr102,fr173,fr230,fr235,fr236],[0,3,3,4,3,1,2,3,8]⟩,⟨[fr215,fr167,fr168,fr169],[0,1,1,1]⟩]
private theorem frk8:FQ.allOk 18 frc8=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem cLocalP64At256x65_0:Rules53 .p 256 ⟨18324967,17589418,-16520460,4260859,9389746,-13650004,-3550398,0,862866,50,248347,1969607,-4526584,1175326,198474,290045,477100⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 0 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 1 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 0 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.floor,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,av,ez,ezr,erz,hz.hw,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.hr,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,ue,ezr,erz,z0x0,z0x1,d1x2,d1x3,trivial⟩
    ·rcases step53 p (1179) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,z0x0,z0x1,d1x3,d3x0,d4x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d3x0,d3x1,d3x5,ve,vr,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uk,ez,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 15 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,uk,cm,hg,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 0 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 16 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x1,z0x2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 1 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x1,z0x2,d0x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 17 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,uv,cm,hg,z0x0,z0x1,z0x2,d0x0,trivial⟩
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases h.bucket hg with d2x0|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩|⟨d2x0,d2x1⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases step53 k (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 18 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ef,her,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 19 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,her,z0x0,z0x1,z0x2,d1x0,d2x0,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 2 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,um,hg,ef,z0x0,z0x1,z0x2,d0x0,d1x0,d3x1,d3x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 3 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 4 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 5 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,z0x0,z0x1,z0x2,d0x0,d2x0,d2x1,trivial⟩
    ·rcases step53 r (257) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 6 ⟨ζ,hg,z0x0,d0x0,d1x1,d1x3,d2x0,trivial⟩
     ·rcases h.bucket hg with d3x0|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩|⟨d3x0,d3x1⟩
      ·rcases splitGap53 h.q.hp (by decide) (128) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 20 ⟨ζ,h.q.he.2,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 21 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d1x0,d1x5,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 7 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 8 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 9 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,z0x0,z0x1,z0x2,d0x0,d1x0,d1x1,d1x5,d3x0,d3x1,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 10 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,uv,av,cm,ie,gr,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 0 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 11 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 1 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 12 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 2 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 13 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,uv,hg,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases step53 k (0) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 i (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 22 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,hk,g0x0,wax0,wax1,wax2,d1x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 23 ⟨ζ,h.q.hc,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,re,hs,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 24 ⟨ζ,h.q.hc,h.q.he.2,h.bi,h.cz,h.pay.pos,uk,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d2x1,d2x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 25 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ue,hk,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
    ·have vr:=hv d0x0
     rcases splitGap53 h.q.hp (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 26 ⟨ζ,h.q.he.2,vr,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 27 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hs,g0x0,wax0,wax1,wax2,d0x0,d0x5,d1x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 3 ⟨ζ,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 14 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,ue,cm,hk,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 15 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 16 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (255) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (127) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 28 ⟨ζ,h.q.he.2,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 29 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,ie,hw,wax0,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 18 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,hw,high.eq,wax0,d0x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 20 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,trivial⟩
   ·rcases step53 r (179) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 21 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0,trivial⟩
     ·rcases step53 r (178) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 22 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·rcases step53 k (165) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 30 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 31 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 4 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,ya,hg,high.eq,wax0,d0x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 23 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 32 ⟨ζ,h.q.he.2,d0x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 33 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (89) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 34 ⟨ζ,h.q.he.2,d0x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 5 ⟨ζ,ay,d3x1,d4x0,trivial⟩
        ·rcases step53 r (180) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ya,hg,high.eq,wax0,wax1,wax2,d2x0,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk1 35 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,wax0,wax1,wax2,d1x0,d2x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 25 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,high.eq,wax0,wax1,wax2,d2x0,d3x2,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d2x1,d2x2,trivial⟩
     ·rcases step53 r (180) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 27 ⟨ζ,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 28 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 29 ⟨ζ,h.q.hc,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.floor,uv,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,d0x1,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (84) with d1x0|d1x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 31 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d1x0,trivial⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases step53 k (277) with d3x0|d3x0
        ·rcases step53 b (0) with d4x0|d4x0
         ·rcases step53 i (0) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 32 ⟨ζ,h.q.ha,lm,high.eq,g0x0,wax0,d0x1,d3x0,d5x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 33 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 34 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,d1x0,d2x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk4 35 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,d0x0,d0x2,d0x3,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,d0x3,d2x0,d2x1,d2x5,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 1 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,eq7,d0x0,d0x3,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 3 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x2,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb2 g0x0 with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 7 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 8 ⟨ζ,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 9 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases hb3 g0x0 with d0x0|⟨d0x0,d0x1,d0x2⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 10 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,la,high.eq,g0x0,g0x1,y,d0x0,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (255) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 11 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,lm,g0x0,d1x0,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.highCash64 high with ⟨d4x0,d4x1⟩|d4x0|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 0 ⟨ζ,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 1 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x0,trivial⟩
       ·rcases h.mains60 high with ⟨d5x0,d5x1⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 12 ⟨ζ,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 r (512) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 2 ⟨ζ,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.w2,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 13 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x0,d6x0,trivial⟩
        ·rcases step53 w (1024) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 14 ⟨ζ,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d5x2,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 15 ⟨ζ,h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d1x0,d4x0,d5x1,d6x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 16 ⟨ζ,h.q.hv.1,ie,lm,high.eq,d4x0,d5x1,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 17 ⟨ζ,h.q.hv.1,ie,lm,high.eq,d4x0,d5x1,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 18 ⟨ζ,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x1,d4x2,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 7 ⟨ζ,ay,d4x1,d5x0,trivial⟩
        ·rcases step53 k (512) with d6x0|d6x0
         ·rcases step53 i (0) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 19 ⟨ζ,h.q.hv.1,h.b0,h.so,high.eq,g0x0,d0x0,d4x1,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 3 ⟨ζ,h.q.he.2,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,g0x0,g0x1,y,d0x0,d0x1,d0x2,d1x0,d2x0,d3x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 20 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x0,d4x1,d6x0,trivial⟩
      ·rcases splitGap53 h.q.hp (by decide) (256) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 21 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,lm,g0x0,d3x2,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 4 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,um,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d3x1,d4x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (256) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 22 ⟨ζ,h.q.he.2,h.q.hv.2,high.eq,high.w2,g0x0,d2x0,d2x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 23 ⟨ζ,h.q.hi,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ie,high.eq,g0x0,g0x1,y,d0x0,d0x1,d0x2,d2x0,d2x1,d2x5,d3x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 24 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,g0x1,y,d0x0,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 25 ⟨ζ,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,cm,lm,la,high.eq,high.w2,g0x1,y,trivial⟩
theorem cLocalP64At256x65_1:Rules53 .p 256 ⟨1804296850,1768336785,-1660918710,422333818,949996320,-1372323118,-378379284,0,15000000020,1975028977,24967287,165928115,-436857381,15000010000,14414262,33294267,46554255⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  simp only[Mode53.zero,Zero,Mode53.spec] at cost
  rcases cost with ⟨z0x0,z0x1,z0x2,z0x3⟩|⟨z0x0,z0x1,z0x2,z0x3,z0x4⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 5 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 6 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.so,h.pay.pos,h.pay.pole.1,un,ue,ezr,erz,z0x0,z0x1,z0x2,z0x3,z0x4,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 5 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,h.pay.floor,ezr,erz,az,z0x0,z0x1,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,uv,ez,ezr,z0x0,z0x1,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,ut,ezr,erz,hz.hw,z0x0,z0x1,d1x0,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,h.oddLimit,un,ay,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,ut,ezr,erz,az,z0x0,z0x1,d1x2,d1x3,trivial⟩
    ·rcases step53 p (1179) with d2x0|d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 a (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.limit,ut,ez,z0x0,z0x1,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,ut,erz,z0x0,z0x1,d1x0,d1x3,d3x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.bi,h.cz,h.limit,h.pay.pole.1,ut,ue,ez,z0x0,z0x1,d1x3,d3x0,d4x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,z0x0,z0x1,d1x3,d2x0,d3x0,d3x1,d3x5,ve,vr,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.hv.1,h.bi,h.cz,h.limit,h.pay.pole.1,un,ezr,erz,z0x0,z0x1,d1x3,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.bi,h.cz,h.limit,h.pay.pole.1,un,ez,ezr,erz,z0x0,z0x1,d1x3,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.pay.floor,um,rb,ez,ezr,erz,az,hz.hw,z0x0,z0x1,z0x2,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 18 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.b0,h.so,az,hz.hw,z0x0,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x1,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.pole.1,re,ez,ezr,erz,az,hz.hw,z0x0,z0x1,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,z0x2,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 frk0 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uk,ez,kwz,z0x0,z0x1,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  simp only[Mode53.far,Mode53.spec] at cost
  rcases costs53 cost hp with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1,z0x2⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 21 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,uv,uk,cm,hg,ie,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 27 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hg,z0x0,z0x1,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 22 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,gr,z0x1,z0x2,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 23 ⟨ζ,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,cm,hg,ie,z0x0,z0x1,z0x2,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 28 ⟨ζ,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,cm,hg,gr,z0x0,z0x1,z0x2,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 29 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.q.hv.2,h.bi,h.cz,h.pay.floor,ut,uv,av,cm,hg,ie,her,hw,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 8 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 30 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 9 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 31 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 10 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 32 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,hg,ie,hs,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,ur,hs,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 11 ⟨ζ,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,hs,hX,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 33 ⟨ζ,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,uk,ur,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 34 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk5 35 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 0 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,ie,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,hg,high.eq,wax0,wax1,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (102) with d0x0|d0x0
    ·rcases step53 r (204) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 2 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 3 ⟨ζ,h.q.hc,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,ut,av,hg,la,high.eq,wax0,wax1,wax2,wax3,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 25 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ie,g0x0,wax0,wax1,wax2,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 4 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,wax3,d1x1,d1x2,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (89) with d0x0|d0x0
    ·rcases step53 k (165) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 5 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.ha,h.b0,h.cz,h.pay.pos,h.pay.pole.1,av,hg,la,high.eq,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.highCash64 high with ⟨d2x0,d2x1⟩|d2x0|⟨d2x0,d2x1,d2x2,d2x3⟩|⟨d2x0,d2x1,d2x2,d2x3⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ie,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,hg,high.eq,wax0,wax1,wax2,d1x0,d2x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,h.pay.floor,hg,ie,high.eq,wax0,wax1,wax2,d1x0,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,hg,high.eq,wax0,wax1,wax2,d1x1,d1x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 11 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
     ·rcases step53 T (191) with d1x0|d1x0
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 12 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0,trivial⟩
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 p (793) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 13 ⟨ζ,h.q.hv.1,h.q.hv.2,un,ie,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d6x0,trivial⟩
           ·rcases step53 k (276) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 14 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d7x0,trivial⟩
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 p (848) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 15 ⟨ζ,un,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,d3x0,d9x0,d10x0,trivial⟩
               ·rcases step53 k (277) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 16 ⟨ζ,lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d8x0,d11x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,ie,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d3x0,d4x0,d5x0,d7x0,d8x0,d9x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d5x0,d7x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 20 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d5x2,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 27 ⟨ζ,d0x0,d4x4,trivial⟩
       ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases step53 p (816) with d5x0|d5x0
          ·rcases splitGap53 h.modT (by decide) (47) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 21 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,high.eq,high.w5,g0x0,wax0,d0x1,d2x0,d3x0,d5x0,d6x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 28 ⟨ζ,un,d1x0,d6x0,trivial⟩
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 12 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0,trivial⟩
            ·rcases splitGap53 h.modT (by decide) (47) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ya,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d3x0,d6x0,d7x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 29 ⟨ζ,un,d1x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d2x0,d3x0,d4x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 30 ⟨ζ,d0x0,d4x4,trivial⟩
        ·rcases step53 p (823) with d4x0|d4x0
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 14 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d5x0,d6x0,trivial⟩
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 15 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d6x0,d7x0,trivial⟩
            ·rcases step53 e (0) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 31 ⟨ζ,h.q.hv.1,ie,high.w5,g0x0,wax0,d5x0,d7x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,uv,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d1x0,d3x0,d7x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 24 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d3x0,d4x0,d5x0,trivial⟩
         ·rcases step53 k (277) with d5x0|d5x0
          ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 16 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d5x0,d6x0,trivial⟩
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 17 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d6x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d0x1,d4x0,d5x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,uv,high.eq,g0x0,wax1,eq7,d0x1,d1x0,d3x0,d3x2,d5x0,trivial⟩
      ·rcases splitGap53 h.q.hp (by decide) (85) with d2x0|d2x0
       ·rcases step53 r (170) with d3x0|d3x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 27 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,ie,lm,d3x0,trivial⟩
        ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
         ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
          ·rcases step53 k (276) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 28 ⟨ζ,h.q.hv.1,h.q.hv.2,ie,lm,high.eq,g0x0,wax0,d6x0,trivial⟩
           ·rcases step53 p (795) with d7x0|d7x0
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 29 ⟨ζ,h.pay.floor,high.eq,high.w5,g0x0,eq7,d2x0,d6x0,d7x0,d9x0,trivial⟩
              ·rcases step53 T (192) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,ie,high.eq,g0x0,wax1,eq7,d0x1,d3x0,d4x0,d5x0,d6x0,d8x0,d9x0,d10x0,trivial⟩
               ·rcases splitGap53 h.modT (by decide) (48) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 32 ⟨ζ,d5x0,d10x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,h.pay.floor,ie,high.eq,g0x0,wax1,eq7,d3x0,d4x0,d5x0,d6x0,d8x0,d9x0,d11x0,trivial⟩
             ·rcases step53 T (192) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 32 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,high.eq,g0x0,wax1,eq7,d0x1,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0,d9x0,trivial⟩
              ·rcases splitGap53 h.modT (by decide) (48) with d10x0|d10x0
               ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 33 ⟨ζ,d5x0,d9x0,d10x0,trivial⟩
               ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 33 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,high.eq,g0x0,wax1,eq7,d2x0,d3x0,d4x0,d5x0,d6x0,d8x0,d10x0,trivial⟩
            ·rcases step53 b (0) with d8x0|d8x0
             ·rcases step53 i (0) with d9x0|d9x0
              ·rcases step53 T (192) with d10x0|d10x0
               ·rcases step53 p (830) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 34 ⟨ζ,un,lm,high.eq,g0x0,wax0,d0x1,d2x0,d3x0,d9x0,d10x0,d11x0,trivial⟩
                ·rcases step53 k (277) with d12x0|d12x0
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk6 35 ⟨ζ,lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d12x0,trivial⟩
                 ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,g0x0,wax1,eq7,d0x1,d2x0,d3x0,d4x0,d5x0,d8x0,d10x0,d12x0,trivial⟩
               ·rcases step53 k (277) with d11x0|d11x0
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 1 ⟨ζ,lm,high.eq,g0x0,wax0,d2x0,d3x0,d9x0,d11x0,trivial⟩
                ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.cz,h.pay.floor,g0x0,wax1,eq7,d0x1,d2x0,d3x0,d4x0,d5x0,d8x0,d11x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 34 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.cz,ie,g0x0,wax1,eq7,d1x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk2 35 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,g0x0,wax1,eq7,d1x0,d2x0,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 3 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,hg,lm,d2x0,d5x2,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 0 ⟨ζ,d1x0,d4x4,trivial⟩
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·rcases h.uCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4⟩
         ·rcases step53 p (816) with d5x0|d5x0
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 18 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0,trivial⟩
            ·rcases step53 r (172) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 19 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d7x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,ie,high.eq,high.w5,g0x0,wax0,wax1,d1x0,d4x0,d6x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,h.pay.floor,ie,high.eq,g0x0,wax1,eq7,d0x1,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
          ·rcases step53 k (277) with d6x0|d6x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,ie,high.w5,g0x0,wax0,wax1,d1x0,d2x0,d4x0,d5x0,d6x0,trivial⟩
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ay,high.eq,g0x0,wax0,wax1,d0x1,d2x0,d3x0,d4x0,d7x0,trivial⟩
            ·rcases step53 T (192) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ya,high.eq,g0x0,wax1,eq7,d0x1,d3x0,d4x0,d6x0,d7x0,d8x0,trivial⟩
             ·rcases splitGap53 h.modT (by decide) (48) with d9x0|d9x0
              ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 2 ⟨ζ,d4x0,d8x0,d9x0,trivial⟩
              ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,ya,hg,high.eq,wax1,eq7,d3x0,d4x0,d6x0,d7x0,d9x0,trivial⟩
         ·rcases splitGap53 h.modT (by decide) (47) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 3 ⟨ζ,um,d1x0,d5x0,trivial⟩
          ·rcases step53 k (277) with d6x0|d6x0
           ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (1) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 23 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,g0x0,wax0,d2x0,d6x0,d7x0,trivial⟩
            ·rcases step53 r (172) with d8x0|d8x0
             ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 24 ⟨ζ,h.q.hv.1,ya,hg,ie,lm,d2x0,d7x0,d8x0,trivial⟩
             ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.bi,h.cz,h.pay.floor,um,ie,high.eq,high.w5,g0x0,wax0,wax1,d5x0,d6x0,d8x0,trivial⟩
           ·rcases step53 r (172) with d7x0|d7x0
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 7 ⟨ζ,hg,high.eq,eq7,d4x2,d6x0,d7x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.floor,um,high.eq,g0x0,wax1,eq7,d3x0,d5x0,d6x0,d7x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 4 ⟨ζ,d1x0,d3x4,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (85) with d1x0|d1x0
      ·rcases step53 r (170) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 9 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d0x1,d2x0,trivial⟩
       ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x2,d0x3,d1x0,d2x0,d3x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 11 ⟨ζ,h.q.he.2,h.q.hv.2,hg,high.eq,high.w2,d1x0,d3x0,d3x1,trivial⟩
      ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
       ·rcases h.highCash64 high with ⟨d3x0,d3x1⟩|d3x0|⟨d3x0,d3x1,d3x2,d3x3⟩|⟨d3x0,d3x1,d3x2,d3x3⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 frk3 5 ⟨ζ,d0x0,d3x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x3,d1x0,d2x0,d3x0,trivial⟩
        ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f18 frk8 25 ⟨ζ,ay,d3x1,d4x0,trivial⟩
         ·rcases step53 p (2109) with d5x0|d5x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.bi,h.cz,ut,ie,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x3,d5x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x1,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d1x0,d2x0,d3x2,d3x3,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d0x3,d1x0,d2x0,d2x1,d2x5,trivial⟩
     ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
      ·rcases step53 k (277) with d2x0|d2x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 17 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x1,d1x0,d2x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax1,eq7,d0x0,d0x2,d0x3,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 19 ⟨ζ,h.q.he.2,h.q.hi,high.w2,d0x2,d1x0,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,d0x0,d0x1,d0x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.bi,h.cz,h.pay.pole.1,h.pay.floor,ut,av,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 23 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 24 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,lm,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 frk7 25 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,av,cm,lm,high.w2,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
