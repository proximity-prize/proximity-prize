import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Price60
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
import ProximityPrize.SubmissionBinaryLower.FarkasCheckQ
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 649183233 (.sub (.v 0) (.v 1))) (.mul 649183153 (.v 1))) (.mul (-370624376) (.v 2))) (.mul 100000200 (.v 3))) (.mul 340266722 (.sub (.v 4) (.v 5)))) (.mul (-208280097) (.v 6))) (.mul (-38638251) (.sub (.v 7) (.v 5)))) (.mul 69319125 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 81948844 (.v 11))) (.mul 38187220 (.v 12))) (.mul (-34498177) (.v 10))) (.mul 20 (.v 13))) (.mul 24599524 (.v 14))) (.mul 4552711 (.v 15))) (.k 0)
private noncomputable def fz1:FQC.R:=.le (.k 0) (.v 11)
private noncomputable def fz2:FQC.R:=.le (.k 0) (.v 0)
private noncomputable def fz3:FQC.R:=.le (.k 0) (.v 4)
private noncomputable def fz4:FQC.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fz5:FQC.R:=.le (.v 1) (.v 0)
private noncomputable def fz6:FQC.R:=.le (.k 0) (.v 13)
private noncomputable def fz7:FQC.R:=.le (.k 0) (.v 12)
private noncomputable def fz8:FQC.R:=.le (.k 0) (.v 10)
private noncomputable def fz9:FQC.R:=.le (.v 6) (.v 4)
private noncomputable def fz10:FQC.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fz11:FQC.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fz12:FQC.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fz13:FQC.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fz14:FQC.R:=.le (.k 0) (.v 14)
private noncomputable def fz15:FQC.R:=.le (.k 0) (.v 15)
private noncomputable def fz16:FQC.R:=.le (.neg (.k 16)) (.v 14)
private noncomputable def fz17:FQC.R:=.le (.k 0) (.v 6)
private noncomputable def fz18:FQC.R:=.le (.k 0) (.v 2)
private noncomputable def fz19:FQC.R:=.le (.k 0) (.v 8)
private noncomputable def fz20:FQC.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fz21:FQC.R:=.le (.mul 2 (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fz22:FQC.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fz23:FQC.R:=.le (.k 16) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz24:FQC.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def fz25:FQC.R:=.le (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 18 (.v 10))) (.mul 10 (.v 5))) (.v 12)
private noncomputable def fz26:FQC.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.v 0)) (.k 1))
private noncomputable def fz27:FQC.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fz28:FQC.R:=.le (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6)) (.sub (.add (.k 34) (.mul 31 (.v 0))) (.k 1))
private noncomputable def fz29:FQC.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fz30:FQC.R:=.le (.v 10) (.k 0)
private noncomputable def fz31:FQC.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fz32:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.k 3) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fz33:FQC.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fz34:FQC.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fz35:FQC.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fz36:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.v 8) (.k 3)) (.mul 4 (.v 7))))) (.mul 2 (.v 12))
private noncomputable def fz37:FQC.R:=.le (.v 1) (.k 0)
private noncomputable def fz38:FQC.R:=.le (.v 0) (.k 0)
private noncomputable def fz39:FQC.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fz40:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fz41:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 1)
private noncomputable def fz42:FQC.R:=.le (.sub (.v 8) (.v 9)) (.add (.mul 2 (.v 4)) (.mul 2 (.v 0)))
private noncomputable def fz43:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.mul 3 (.v 4)) (.mul 2 (.v 8))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fz44:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 10 (.add (.sub (.sub (.mul 7 (.v 8)) (.mul 12 (.v 7))) (.mul 4 (.v 4))) (.k 3)))) (.mul 2 (.v 12))
private noncomputable def fz45:FQC.R:=.le (.k 0) (.v 7)
private noncomputable def fz46:FQC.R:=.le (.v 2) (.k 0)
private noncomputable def fz47:FQC.R:=.le (.v 3) (.k 3)
private noncomputable def fz48:FQC.R:=.le (.v 7) (.k 0)
private noncomputable def fz49:FQC.R:=.le (.v 3) (.k 4)
private noncomputable def fz50:FQC.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def fz51:FQC.R:=.le (.add (.k 3) (.k 1)) (.v 3)
private noncomputable def fz52:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fz53:FQC.R:=.le (.v 4) (.k 0)
private noncomputable def fz54:FQC.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 16 (.k 1))
private noncomputable def fz55:FQC.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fz56:FQC.R:=.le (.mul 16 (.add (.k 1) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz57:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 4)
private noncomputable def fz58:FQC.R:=.le (.v 6) (.k 0)
private noncomputable def fz59:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def fz60:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 0))
private noncomputable def fz61:FQC.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def fz62:FQC.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz63:FQC.R:=.eq (.v 2) (.k 1)
private noncomputable def fz64:FQC.R:=.le (.k 2) (.v 4)
private noncomputable def fz65:FQC.R:=.le (.v 8) (.k 0)
private noncomputable def fz66:FQC.R:=.le (.v 3) (.k 5)
private noncomputable def fz67:FQC.R:=.le (.k 0) (.v 5)
private noncomputable def fz68:FQC.R:=.le (.add (.k 5) (.k 1)) (.v 3)
private noncomputable def fz69:FQC.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fz70:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 8)
private noncomputable def fz71:FQC.R:=.le (.sub (.sub (.sub (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 42 (.v 0))) (.k 16)) (.mul 15 (.v 8))) (.mul 20 (.add (.sub (.sub (.mul 3 (.v 8)) (.mul 5 (.v 7))) (.mul 2 (.v 4))) (.k 1)))) (.mul 2 (.v 12))
private noncomputable def fz72:FQC.R:=.le (.v 8) (.k 1)
private noncomputable def fz73:FQC.R:=.le (.add (.k 1) (.k 1)) (.v 8)
private noncomputable def fz74:FQC.R:=.le (.v 8) (.add (.add (.mul 2 (.v 4)) (.k 1)) (.v 0))
private noncomputable def fz75:FQC.R:=.le (.v 8) (.k 2)
private noncomputable def fz76:FQC.R:=.le (.add (.k 2) (.k 1)) (.v 8)
private noncomputable def fz77:FQC.R:=.eq (.v 8) (.k 1)
private noncomputable def fz78:FQC.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fz79:FQC.R:=.le (.sub (.add (.sub (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 40 (.v 4))) (.mul 10 (.v 8))) (.k 2)) (.mul 3 (.add (.add (.v 12) (.k 34)) (.mul 31 (.v 0))))
private noncomputable def fz80:FQC.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fz81:FQC.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 16))
private noncomputable def fz82:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 1))
private noncomputable def fz83:FQC.R:=.le (.v 6) (.k 1)
private noncomputable def fz84:FQC.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fz85:FQC.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 15)
private noncomputable def fz86:FQC.R:=.le (.v 5) (.k 0)
private noncomputable def fz87:FQC.R:=.le (.mul 2 (.add (.k 1) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz88:FQC.R:=.le (.v 5) (.k 1)
private noncomputable def fz89:FQC.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fz90:FQC.R:=.le (.k 2) (.v 10)
private noncomputable def fz91:FQC.R:=.le (.k 3) (.v 8)
private noncomputable def fz92:FQC.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fz93:FQC.R:=.eq (.v 6) (.k 0)
private noncomputable def fz94:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 649183233 (.sub (.v 0) (.v 1))) (.mul 649183153 (.v 1))) (.mul (-370624376) (.v 2))) (.mul 100000200 (.v 3))) (.mul 340266722 (.sub (.v 4) (.v 5)))) (.mul (-208280097) (.v 6))) (.mul (-38638251) (.sub (.v 7) (.v 5)))) (.mul 69319125 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 81948844 (.v 11))) (.mul 50 (.v 6))) (.mul 38187220 (.v 12))) (.mul (-34498177) (.v 10))) (.mul (-234979369) (.v 16))) (.mul 20 (.v 13))) (.mul 24599524 (.v 14))) (.mul 4552711 (.v 15))) (.k 0)
private noncomputable def fz95:FQC.R:=.le (.k 0) (.v 1)
private noncomputable def fz96:FQC.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fz97:FQC.R:=.le (.sub (.v 16) (.k 16)) (.v 11)
private noncomputable def fz98:FQC.R:=.le (.k 16) (.v 16)
private noncomputable def fz99:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 15)
private noncomputable def fz100:FQC.R:=.le (.sub (.mul 2 (.v 16)) (.v 0)) (.v 4)
private noncomputable def fz101:FQC.R:=.le (.add (.v 8) (.mul 2 (.v 16))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fz102:FQC.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fz103:FQC.R:=.le (.sub (.add (.mul 2 (.v 16)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fz104:FQC.R:=.le (.v 16) (.v 4)
private noncomputable def fz105:FQC.R:=.le (.add (.k 16) (.v 6)) (.v 4)
private noncomputable def fz106:FQC.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz107:FQC.R:=.le (.mul (-15) (.k 16)) (.v 15)
private noncomputable def fz108:FQC.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fz109:FQC.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fz110:FQC.R:=.le (.v 17) (.k 16)
private noncomputable def fz111:FQC.R:=.le (.mul (-10) (.k 16)) (.v 15)
private noncomputable def fz112:FQC.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 16))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def fz113:FQC.R:=.le (.sub (.mul 4 (.v 16)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def fz114:FQC.R:=.le (.v 17) (.mul 2 (.k 16))
private noncomputable def fz115:FQC.R:=.le (.mul 2 (.k 16)) (.v 14)
private noncomputable def fz116:FQC.R:=.le (.mul (-2) (.k 16)) (.v 15)
private noncomputable def fz117:FQC.R:=.le (.v 17) (.mul 3 (.k 16))
private noncomputable def fz118:FQC.R:=.le (.mul 6 (.k 16)) (.v 15)
private noncomputable def fz119:FQC.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fz120:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def fz121:FQC.R:=.eq (.v 16) (.k 16)
private noncomputable def fz122:FQC.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz123:FQC.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fz124:FQC.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fz125:FQC.R:=.le (.mul 4 (.k 16)) (.v 14)
private noncomputable def fz126:FQC.R:=.le (.mul 30 (.k 16)) (.v 15)
private noncomputable def fz127:FQC.R:=.le (.sub (.v 17) (.k 16)) (.v 14)
private noncomputable def fz128:FQC.R:=.le (.mul 2 (.k 16)) (.v 16)
private noncomputable def fz129:FQC.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 17))) (.v 15)
private noncomputable def fz130:FQC.R:=.eq (.v 11) (.v 16)
private noncomputable def fz131:FQC.R:=.eq (.v 16) (.mul 3 (.k 16))
private noncomputable def fz132:FQC.R:=.le (.mul 2 (.v 16)) (.mul 3 (.v 11))
private noncomputable def fz133:FQC.R:=.le (.v 17) (.sub (.mul 4 (.v 16)) (.k 16))
private noncomputable def fz134:FQC.R:=.le (.mul 4 (.v 16)) (.v 14)
private noncomputable def fz135:FQC.R:=.le (.mul 4 (.v 16)) (.v 17)
private noncomputable def fz136:FQC.R:=.le (.mul 4 (.k 16)) (.v 11)
private noncomputable def fz137:FQC.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fz138:FQC.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 16)) (.v 8)) (.v 4))
private noncomputable def fz139:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 16))
private noncomputable def fz140:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 16))
private noncomputable def fz141:FQC.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fz142:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 16))
private noncomputable def fz143:FQC.R:=.le (.mul 0 (.k 16)) (.v 15)
private noncomputable def fz144:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 16))
private noncomputable def fz145:FQC.R:=.le (.mul (-13) (.k 16)) (.v 15)
private noncomputable def fz146:FQC.R:=.le (.v 4) (.k 14)
private noncomputable def fz147:FQC.R:=.le (.add (.k 14) (.k 1)) (.v 4)
private noncomputable def fz148:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 16))
private noncomputable def fz149:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 16))
private noncomputable def fz150:FQC.R:=.le (.v 4) (.k 11)
private noncomputable def fz151:FQC.R:=.le (.v 4) (.k 10)
private noncomputable def fz152:FQC.R:=.le (.mul (-3) (.k 16)) (.v 15)
private noncomputable def fz153:FQC.R:=.le (.add (.k 10) (.k 1)) (.v 4)
private noncomputable def fz154:FQC.R:=.le (.v 7) (.k 21)
private noncomputable def fz155:FQC.R:=.le (.add (.k 21) (.k 1)) (.v 7)
private noncomputable def fz156:FQC.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 16)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fz157:FQC.R:=.le (.add (.k 11) (.k 1)) (.v 4)
private noncomputable def fz158:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 5))
private noncomputable def fz159:FQC.R:=.le (.mul 2 (.add (.k 5) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz160:FQC.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fz161:FQC.R:=.le (.v 4) (.k 12)
private noncomputable def fz162:FQC.R:=.le (.add (.k 12) (.k 1)) (.v 4)
private noncomputable def fz163:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 16))
private noncomputable def fz164:FQC.R:=.le (.mul (-12) (.k 16)) (.v 15)
private noncomputable def fz165:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 4))
private noncomputable def fz166:FQC.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fz167:FQC.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)))) (.mul 2 (.v 12))
private noncomputable def fz168:FQC.R:=.le (.mul 2 (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz169:FQC.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fz170:FQC.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fz171:FQC.R:=.le (.sub (.sub (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 15 (.v 6))) (.mul 42 (.v 0))) (.k 31)) (.mul 15 (.v 8))) (.mul 20 (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))))) (.mul 2 (.v 12))
private noncomputable def fz172:FQC.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 16)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fz173:FQC.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fz174:FQC.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fz175:FQC.R:=.le (.sub (.sub (.add (.mul 5 (.add (.add (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.v 8)) (.v 6))) (.mul 35 (.v 6))) (.k 25)) (.mul 21 (.v 0))) (.v 12)
private noncomputable def fz176:FQC.R:=.le (.add (.add (.sub (.sub (.sub (.mul 8 (.v 3)) (.mul 4 (.v 7))) (.k 34)) (.mul 31 (.v 0))) (.v 8)) (.v 6)) (.v 12)
private noncomputable def fz177:FQC.R:=.le (.mul 7 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz178:FQC.R:=.le (.mul (-9) (.k 16)) (.v 15)
private noncomputable def fz179:FQC.R:=.le (.mul 8 (.k 16)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz180:FQC.R:=.eq (.v 16) (.mul 2 (.k 16))
private noncomputable def fz181:FQC.R:=.le (.mul (-6) (.k 16)) (.v 15)
private noncomputable def fz182:FQC.R:=.le (.mul 4 (.k 16)) (.v 16)
private noncomputable def fz183:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.sub (.v 0) (.v 1))) (.mul 305746660 (.v 1))) (.mul (-288208737) (.v 2))) (.mul 100000200 (.v 3))) (.mul 133320828 (.sub (.v 4) (.v 5)))) (.mul (-72425712) (.v 6))) (.mul (-49016583) (.sub (.v 7) (.v 5)))) (.mul 30890910 (.v 9))) (.mul 36212881 (.v 8))) (.mul 17624393 (.v 10))) (.mul 9554570 (.v 11))) (.mul 1716159 (.v 12))) (.k 0)
private noncomputable def fz184:FQC.R:=.le (.k 0) (.v 9)
private noncomputable def fz185:FQC.R:=.le (.mul 2 (.v 5)) (.v 8)
private noncomputable def fz186:FQC.R:=.le (.neg (.k 16)) (.v 11)
private noncomputable def fz187:FQC.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fz188:FQC.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fz189:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.sub (.v 0) (.v 1))) (.mul 305746660 (.v 1))) (.mul (-288208737) (.v 2))) (.mul 100000200 (.v 3))) (.mul 133320828 (.sub (.v 4) (.v 5)))) (.mul (-72425712) (.v 6))) (.mul (-49016583) (.sub (.v 7) (.v 5)))) (.mul 30890910 (.v 11))) (.mul 50 (.v 6))) (.mul 36212881 (.v 10))) (.mul (-89702997) (.v 15))) (.mul 17624393 (.v 12))) (.mul 9554570 (.v 13))) (.mul 1716159 (.v 14))) (.k 0)
private noncomputable def fz190:FQC.R:=.le (.neg (.k 16)) (.v 13)
private noncomputable def fz191:FQC.R:=.le (.sub (.v 15) (.k 16)) (.v 11)
private noncomputable def fz192:FQC.R:=.le (.k 16) (.v 15)
private noncomputable def fz193:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 14)
private noncomputable def fz194:FQC.R:=.le (.add (.v 8) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fz195:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.sub (.v 0) (.v 1))) (.mul 305746660 (.v 1))) (.mul (-288208737) (.v 2))) (.mul 100000200 (.v 3))) (.mul 133320828 (.sub (.v 4) (.v 5)))) (.mul (-72425712) (.v 6))) (.mul (-49016583) (.sub (.v 7) (.v 5)))) (.mul 30890910 (.v 9))) (.mul 50 (.v 6))) (.mul 36212881 (.v 8))) (.mul (-89702997) (.v 13))) (.mul 17624393 (.v 10))) (.mul 9554570 (.v 11))) (.mul 1716159 (.v 12))) (.k 0)
private noncomputable def fz196:FQC.R:=.le (.sub (.v 13) (.k 16)) (.v 9)
private noncomputable def fz197:FQC.R:=.le (.k 16) (.v 13)
private noncomputable def fz198:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 16))) (.v 12)
private noncomputable def fz199:FQC.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fz200:FQC.R:=.le (.v 13) (.v 4)
private noncomputable def fz201:FQC.R:=.le (.mul (-15) (.k 16)) (.v 12)
private noncomputable def fz202:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.sub (.v 0) (.v 1))) (.mul 305746660 (.v 1))) (.mul (-288208737) (.v 2))) (.mul 100000200 (.v 3))) (.mul 133320828 (.sub (.v 4) (.v 5)))) (.mul (-72425712) (.v 6))) (.mul (-49016583) (.sub (.v 7) (.v 5)))) (.mul 30890910 (.v 10))) (.mul 50 (.v 6))) (.mul 36212881 (.v 9))) (.mul (-89702997) (.v 14))) (.mul 17624393 (.v 11))) (.mul 9554570 (.v 12))) (.mul 1716159 (.v 13))) (.k 0)
private noncomputable def fz203:FQC.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fz204:FQC.R:=.le (.k 16) (.v 14)
private noncomputable def fz205:FQC.R:=.le (.v 15) (.k 16)
private noncomputable def fz206:FQC.R:=.le (.mul (-10) (.k 16)) (.v 13)
private noncomputable def fz207:FQC.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fz208:FQC.R:=.le (.v 14) (.k 16)
private noncomputable def fz209:FQC.R:=.le (.mul (-10) (.k 16)) (.v 12)
private noncomputable def fz210:FQC.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fz211:FQC.R:=.le (.v 15) (.mul 2 (.k 16))
private noncomputable def fz212:FQC.R:=.le (.mul 2 (.k 16)) (.v 12)
private noncomputable def fz213:FQC.R:=.le (.mul (-2) (.k 16)) (.v 13)
private noncomputable def fz214:FQC.R:=.le (.v 14) (.mul 2 (.k 16))
private noncomputable def fz215:FQC.R:=.le (.mul 2 (.k 16)) (.v 11)
private noncomputable def fz216:FQC.R:=.le (.mul (-2) (.k 16)) (.v 12)
private noncomputable def fz217:FQC.R:=.le (.v 15) (.mul 3 (.k 16))
private noncomputable def fz218:FQC.R:=.le (.mul 6 (.k 16)) (.v 13)
private noncomputable def fz219:FQC.R:=.le (.v 14) (.mul 3 (.k 16))
private noncomputable def fz220:FQC.R:=.le (.mul 6 (.k 16)) (.v 12)
private noncomputable def fz221:FQC.R:=.eq (.v 13) (.k 16)
private noncomputable def fz222:FQC.R:=.le (.mul 30 (.k 16)) (.v 12)
private noncomputable def fz223:FQC.R:=.le (.sub (.v 14) (.k 16)) (.v 10)
private noncomputable def fz224:FQC.R:=.le (.sub (.v 15) (.k 16)) (.v 12)
private noncomputable def fz225:FQC.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def fz226:FQC.R:=.le (.mul 2 (.k 16)) (.v 13)
private noncomputable def fz227:FQC.R:=.le (.sub (.v 14) (.k 16)) (.v 11)
private noncomputable def fz228:FQC.R:=.le (.add (.mul (-6) (.k 16)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def fz229:FQC.R:=.eq (.v 9) (.v 13)
private noncomputable def fz230:FQC.R:=.eq (.v 13) (.mul 3 (.k 16))
private noncomputable def fz231:FQC.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 9))
private noncomputable def fz232:FQC.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 16))
private noncomputable def fz233:FQC.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fz234:FQC.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fz235:FQC.R:=.le (.mul 4 (.k 16)) (.v 9)
private noncomputable def fz236:FQC.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 8)) (.v 4))
private noncomputable def fz237:FQC.R:=.le (.mul 0 (.k 16)) (.v 13)
private noncomputable def fz238:FQC.R:=.le (.neg (.k 16)) (.v 12)
private noncomputable def fz239:FQC.R:=.le (.mul (-13) (.k 16)) (.v 13)
private noncomputable def fz240:FQC.R:=.le (.k 2) (.v 9)
private noncomputable def fz241:FQC.R:=.le (.v 3) (.k 9)
private noncomputable def fz242:FQC.R:=.le (.mul (-3) (.k 16)) (.v 12)
private noncomputable def fz243:FQC.R:=.le (.add (.k 9) (.k 1)) (.v 3)
private noncomputable def fz244:FQC.R:=.le (.v 3) (.k 10)
private noncomputable def fz245:FQC.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def fz246:FQC.R:=.le (.mul (-3) (.k 16)) (.v 13)
private noncomputable def fz247:FQC.R:=.eq (.v 14) (.k 16)
private noncomputable def fz248:FQC.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fz249:FQC.R:=.le (.mul (-12) (.k 16)) (.v 13)
private noncomputable def fz250:FQC.R:=.le (.v 9) (.k 0)
private noncomputable def fz251:FQC.R:=.le (.v 3) (.k 13)
private noncomputable def fz252:FQC.R:=.le (.add (.k 13) (.k 1)) (.v 3)
private noncomputable def fz253:FQC.R:=.le (.mul (-9) (.k 16)) (.v 13)
private noncomputable def fz254:FQC.R:=.le (.mul (-15) (.k 16)) (.v 13)
private noncomputable def fz255:FQC.R:=.eq (.v 14) (.mul 2 (.k 16))
private noncomputable def fz256:FQC.R:=.eq (.v 10) (.v 14)
private noncomputable def fz257:FQC.R:=.le (.mul (-6) (.k 16)) (.v 13)
private noncomputable def fz258:FQC.R:=.eq (.v 14) (.mul 3 (.k 16))
private noncomputable def fz259:FQC.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 10))
private noncomputable def fz260:FQC.R:=.le (.mul 4 (.k 16)) (.v 10)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3,fz4,fz5,fz6,fz7,fz8,fz9,fz10,fz11,fz12,fz13,fz14,fz15],[2,163897688,1021089404,232909565,46212817,160,40,76374440,138637801,45935818,69642345,138638250,370624376,(-15149132),49199048,9105422]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz3,fz19,fz5,fz6,fz7,fz20,fz21,fz11,fz22,fz23,fz24,fz25],[54,4425237576,1328374296,16546665351,33450262420,1215332286,561501359,4320,1080,1749689661,1000599736,8824200768,3743232750,26231689494,2261587344,245846394,312420219]⟩,⟨[fz0,fz1,fz16,fz3,fz5,fz6,fz26,fz7,fz8,fz9,fz10,fz27,fz12,fz23,fz24,fz28,fz29],[84,6883702896,2066360016,18327148762,6720,1680,18579827578,3207726480,5822787642,769576702,2924978490,5822806500,15566223792,7368200425,382427724,1159727654,25562361732]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz3,fz5,fz6,fz10,fz27,fz22,fz23,fz24,fz30,fz31,fz32,fz33],[2,163897688,49199048,996367772,938990580,1859289896,160,40,440266721,1728390436,1221991866,349923502,9105422,231986575,673259118,38187220,1589752186]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz34,fz5,fz6,fz26,fz7,fz10,fz22,fz23,fz24,fz30,fz32,fz35],[40,3277953760,983980960,16820184775,27724409972,1295461832,3200,800,3016284710,924231858,8805334420,23643246300,2377310750,182108440,4639731500,301628471,2772765000]⟩,⟨[fz0,fz1,fz16,fz17,fz3,fz6,fz26,fz8,fz10,fz11,fz12,fz23,fz24,fz28,fz36,fz37,fz38],[12,983386128,295194288,1113235441,909327898,240,6630465851,831826806,417854070,831829500,2223746256,2586008510,54632532,243233749,229123320,960,16003692714]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz7,fz10,fz27,fz39,fz23,fz24,fz30,fz36,fz37,fz40,fz33],[20,1638976880,491990480,3940077835,14350876480,400,486467498,4402667210,4159153530,3472409685,1066897530,91054220,2319865750,138638451,1600,14573337238,2772771030]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz26,fz7,fz10,fz39,fz23,fz24,fz30,fz36,fz37,fz40,fz35],[20,1638976880,491990480,3940077835,6032569420,400,4159153530,486467498,4402667210,3472409685,1066897530,91054220,2319865750,138638451,1600,10414183708,1386382500]⟩,⟨[fz0,fz1,fz16,fz17,fz3,fz5,fz6,fz7,fz8,fz10,fz27,fz12,fz23,fz24,fz36,fz41,fz33],[20,1638976880,491990480,233834075,10644632720,7160849718,400,486467498,1386378010,696423450,4159153530,3706243760,1066897530,91054220,138638451,7160848118,2772771030]⟩,⟨[fz0,fz1,fz16,fz17,fz5,fz6,fz26,fz7,fz8,fz42,fz10,fz12,fz23,fz24,fz36,fz41,fz35],[20,1638976880,491990480,233834075,675370528,400,4159153530,486467498,1386378010,1163162830,696423450,3706243760,1066897530,91054220,138638451,675368928,2549545330]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz5,fz6,fz7,fz10,fz27,fz39,fz22,fz23,fz24,fz30,fz31,fz43],[70,5736419080,1721966680,36482210059,50250821274,5600,1400,1050676766,15409335235,4852338750,17816962934,29188782330,6993938740,318689770,8119530125,14594384130,811214317]⟩,⟨[fz0,fz1,fz16,fz3,fz6,fz9,fz10,fz27,fz23,fz24,fz30,fz44,fz45,fz46,fz33,fz37,fz38],[2,163897688,49199048,3709887350,40,225624094,440266721,3054977600,349923502,9105422,231986575,38187220,2013956298,741248752,2916339350,160,305496774]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz10,fz27,fz39,fz23,fz24,fz30,fz44,fz46,fz33,fz37,fz47],[4,327795376,98398096,159745360,11898935484,80,880533442,6109955200,451248188,1706825153,18210844,463973150,76374440,871503956,5832678700,320,4027912596]⟩,⟨[fz0,fz1,fz16,fz3,fz6,fz7,fz10,fz11,fz39,fz24,fz30,fz46,fz37,fz40,fz48,fz49],[2,163897688,49199048,1008328636,40,76374440,440266721,138638250,416560194,9105422,231986575,324688558,160,1714926660,405071694,127794792]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz10,fz27,fz39,fz24,fz30,fz44,fz45,fz46,fz33,fz37,fz50],[2,163897688,49199048,79872680,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,3413650306,435751978,2916339350,160,1399694008]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz10,fz27,fz39,fz24,fz30,fz44,fz46,fz33,fz37,fz51,fz52],[2,163897688,49199048,79872680,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,435751978,2916339350,160,1399694008,3413650306]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz5,fz6,fz10,fz27,fz39,fz23,fz24,fz30,fz44,fz46,fz33,fz47],[4,327795376,98398096,159745680,11898935484,320,80,880533442,6109955200,451248188,1706825153,18210844,463973150,76374440,871503636,5832678700,4027912596]⟩,⟨[fz0,fz1,fz16,fz18,fz3,fz5,fz6,fz7,fz8,fz10,fz11,fz12,fz24,fz41,fz48,fz49],[2,163897688,49199048,91871636,591768442,1298366466,40,76374440,184573619,23706527,138638250,416560194,9105422,1298366306,405071694,127794792]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz5,fz6,fz10,fz27,fz39,fz24,fz30,fz44,fz45,fz46,fz33,fz50],[2,163897688,49199048,79872840,2535817436,160,40,440266721,3054977600,225624094,9105422,231986575,38187220,3413650306,435751818,2916339350,1399694008]⟩,⟨[fz0,fz1,fz16,fz18,fz34,fz3,fz5,fz6,fz10,fz27,fz12,fz24,fz30,fz44,fz33,fz51,fz52],[2,163897688,49199048,15496370,305496934,2310193342,160,40,214642627,3054977600,225624094,9105422,6362481,38187220,2916339350,1399694008,3413650306]⟩,⟨[fz0,fz1,fz16,fz18,fz5,fz6,fz7,fz8,fz42,fz10,fz12,fz23,fz24,fz35,fz48,fz49],[2,163897688,49199048,91871636,160,40,76374440,184573619,649183153,23706527,416560194,176649466,9105422,787821403,1111669558,834392656]⟩,⟨[fz0,fz45,fz50,fz53,fz54],[0,4,4,4,1]⟩,⟨[fz0,fz17,fz18,fz34,fz3,fz55,fz28,fz35,fz48,fz56],[0,1,31,31,8,1,1,1,12,2]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz7,fz10,fz24,fz28,fz30,fz44,fz46,fz35,fz48,fz50,fz57,fz58],[2522,206674984568,62039999528,201760,50440,95009802534,555176335181,11481937142,51934652240,292535071075,649183153,934714676272,174822833250,653615699794,280295311328,1297469736116,470101836629]⟩,⟨[fz0,fz18,fz55,fz39,fz28,fz35,fz48,fz50,fz59],[0,31,1,31,1,1,4,8,32]⟩,⟨[fz0,fz1,fz16,fz18,fz3,fz5,fz6,fz7,fz10,fz22,fz24,fz30,fz35,fz52,fz60,fz47],[2,163897688,49199048,1855483860,591768442,160,40,76374440,440266721,1298366306,9105422,231986575,138638250,893294612,881806112,127794792]⟩,⟨[fz0,fz1,fz16,fz18,fz5,fz6,fz26,fz10,fz39,fz22,fz24,fz30,fz44,fz35,fz52,fz60,fz51],[2,163897688,49199048,3937087754,160,40,3054977600,440266721,3799761858,439287324,9105422,231986575,38187220,138638250,3852937630,4013425088,1399694008]⟩,⟨[fz0,fz1,fz16,fz17,fz2,fz5,fz6,fz26,fz7,fz10,fz27,fz61,fz24,fz30,fz44,fz46,fz62],[10,819488440,245995240,2080251005,4808228632,800,200,584756670,349923502,2201333605,693191250,427923570,45527110,1159932875,15974349,3706243760,4083180230]⟩,⟨[fz0,fz17,fz34,fz23,fz28,fz31,fz63,fz64,fz48],[0,2,62,4,2,1,(-62),17,22]⟩,⟨[fz0,fz1,fz16,fz18,fz34,fz3,fz5,fz6,fz10,fz11,fz12,fz23,fz24,fz30,fz44,fz65,fz66],[4,327795376,98398096,30992740,610993868,11447687296,320,80,429285254,277276500,451248188,1706825153,18210844,12724962,76374440,6109955200,4027912596]⟩,⟨[fz0,fz1,fz16,fz3,fz5,fz6,fz7,fz8,fz9,fz67,fz20,fz11,fz24,fz28,fz44,fz65,fz68],[3268,267808822192,80391244432,1422751918059,261440,65360,107045147222,340329758564,579870827925,2194809738076,1211200460768,226534900500,14878259548,56411809726,8875343869,1864816160562,597491542440]⟩,⟨[fz0,fz17,fz3,fz23,fz28,fz69,fz70,fz38],[0,1,8,2,1,12,1,31]⟩]
private theorem fzk0:FQC.allOk 16 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz7,fz10,fz27,fz39,fz24,fz28,fz30,fz44,fz69,fz37,fz40],[170,13931303480,4181919080,28956347095,91892438020,3400,6182602202,37422671285,11784251250,34049796825,773960870,584756670,19718858875,154612599,21308860770,13600,148746107602]⟩,⟨[fz0,fz1,fz16,fz18,fz3,fz5,fz6,fz7,fz8,fz10,fz27,fz12,fz24,fz28,fz44,fz69,fz41],[170,13931303480,4181919080,5093449730,57842641195,85739963682,3400,6182602202,14330937950,3372874460,11784251250,34049796825,773960870,584756670,154612599,21308860770,85739950082]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz5,fz6,fz9,fz10,fz11,fz12,fz23,fz24,fz30,fz71,fz45,fz72],[2,163897688,49199048,305496934,3709887350,160,40,7748185,222390812,138638250,217875909,349923502,9105422,14110666,38187220,1250211898,2673105400]⟩,⟨[fz0,fz27,fz73,fz33],[0,1,1,1]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz7,fz42,fz9,fz10,fz61,fz24,fz30,fz46,fz35,fz53,fz47],[2,163897688,49199048,160,40,76374440,446647306,416560194,440266721,405071694,9105422,231986575,741248752,585285556,706597864,127794792]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz7,fz42,fz9,fz10,fz24,fz30,fz46,fz35,fz49,fz53,fz48],[2,163897688,49199048,160,40,76374440,649183153,416560194,440266721,9105422,231986575,741248752,787821403,127794792,706597864,405071694]⟩,⟨[fz0,fz1,fz16,fz18,fz34,fz5,fz6,fz9,fz10,fz74,fz24,fz30,fz71,fz35,fz53,fz51,fz52],[2,163897688,49199048,2237353582,2978602334,160,40,225624094,440266721,2673105400,9105422,231986575,38187220,138638250,3036017458,1399694008,2649905906]⟩,⟨[fz0,fz18,fz39,fz22,fz23,fz49,fz57,fz60],[0,12,4,4,1,4,8,8]⟩,⟨[fz0,fz1,fz16,fz17,fz5,fz6,fz26,fz7,fz10,fz27,fz23,fz24,fz30,fz71,fz46,fz49,fz62],[56,4589135264,1377573344,7602483859,4480,1120,21265708730,1419982042,12327468188,3881871000,4349520922,254951816,6495624100,359251139,20754965056,6606292304,17469913596]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz7,fz42,fz10,fz39,fz24,fz30,fz71,fz45,fz46,fz35,fz50,fz75],[174,14259098856,4280317176,13920,3480,5231380552,57994252946,38303204727,32707747558,792171714,20182832025,706597864,21286591742,31780893866,70055780696,17145767656,49461850480]⟩,⟨[fz0,fz1,fz16,fz6,fz26,fz7,fz10,fz27,fz22,fz24,fz28,fz30,fz71,fz46,fz50,fz37,fz38],[50,4097442200,1229976200,1000,20564897405,1033422958,11006668025,3465956250,1597181930,227635550,6626977815,5799664375,437969021,15336854940,67339713560,4000,213533928832]⟩,⟨[fz0,fz1,fz16,fz6,fz26,fz7,fz10,fz39,fz24,fz30,fz71,fz46,fz35,fz50,fz76,fz37,fz40],[80,6555907520,1967961920,1600,24217289660,2649905906,17610668840,15649728525,364216880,9279463000,202535847,14000221555,5545530000,2989642200,10039780370,6400,34860591931]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz26,fz7,fz10,fz39,fz24,fz30,fz71,fz46,fz35,fz50,fz76,fz41],[80,6555907520,1967961920,34860591931,1600,24217289660,2649905906,17610668840,15649728525,364216880,9279463000,202535847,14000221555,5545530000,2989642200,10039780370,34860585531]⟩,⟨[fz0,fz73,fz77],[0,1,1]⟩,⟨[fz0,fz17,fz3,fz19,fz23,fz28,fz69,fz38],[0,1,8,1,2,1,12,31]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz7,fz10,fz27,fz39,fz24,fz28,fz30,fz71,fz69,fz37,fz40],[50,4097442200,1229976200,8516572675,27269717220,1000,1806285934,11006668025,3465956250,10014646125,227635550,141671060,5799664375,51537533,6570473950,4000,44434001204]⟩,⟨[fz0,fz1,fz16,fz18,fz3,fz5,fz6,fz7,fz8,fz10,fz27,fz12,fz24,fz28,fz71,fz69,fz41],[50,4097442200,1229976200,1498073450,17255071095,25902782404,1000,1806285934,4214981750,992021900,3465956250,10014646125,227635550,141671060,51537533,6570473950,25902778404]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz3,fz19,fz5,fz6,fz7,fz20,fz21,fz11,fz22,fz23,fz24,fz25],[54,4425237576,1328374296,16546665351,33450262420,1215332286,561501359,4320,1080,1749689661,1000599736,8824200768,3743232750,26231689494,2261587344,245846394,312420219]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz5,fz6,fz7,fz20,fz11,fz12,fz22,fz78,fz23,fz24,fz79,fz25],[918,75229038792,22582363032,456867706645,930673969992,73440,18360,26803323981,37685580528,63634956750,118998335532,497612447784,3577139367,48251652368,4179388698,980466752,5311143723]⟩,⟨[fz0,fz1,fz16,fz18,fz34,fz5,fz6,fz26,fz9,fz10,fz27,fz39,fz23,fz24,fz79,fz30,fz29],[12,983386128,295194288,9673487004,13086097004,960,240,7705531512,700734252,2641600326,831829500,1034882512,4042945165,54632532,152748880,1391919450,10828594212]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz3,fz5,fz6,fz10,fz27,fz22,fz23,fz24,fz30,fz31,fz32,fz33],[2,163897688,49199048,996367772,938990580,1859289896,160,40,440266721,1728390436,1221991866,349923502,9105422,231986575,673259118,38187220,1589752186]⟩,⟨[fz0,fz1,fz16,fz17,fz34,fz5,fz6,fz26,fz7,fz10,fz22,fz61,fz23,fz24,fz30,fz32,fz35],[40,3277953760,983980960,2957979789,1295461832,3200,800,3016284710,924231858,8805334420,9781041314,13862204986,2377310750,182108440,4639731500,301628471,2772765000]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz5,fz6,fz10,fz27,fz39,fz12,fz23,fz24,fz79,fz30,fz36,fz33],[180,14750791920,4427914320,32878231135,175222168740,14400,3600,27312185550,73917444120,9210517865,12311819340,29060777690,819487980,486467498,8566972410,2707148553,61440001620]⟩,⟨[fz0,fz1,fz16,fz17,fz5,fz6,fz26,fz7,fz8,fz42,fz10,fz12,fz23,fz24,fz79,fz36,fz35],[220,18028745680,5411895280,3134982265,17600,4400,47861216730,5097879130,15250158110,12372685550,7660657950,40768681360,12861487710,1001596420,28140372,1609444077,27622893050]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz5,fz6,fz7,fz10,fz27,fz39,fz22,fz23,fz24,fz30,fz31,fz43],[70,5736419080,1721966680,36482210059,50250821274,5600,1400,1050676766,15409335235,4852338750,17816962934,29188782330,6993938740,318689770,8119530125,14594384130,811214317]⟩,⟨[fz0,fz1,fz16,fz17,fz3,fz5,fz6,fz10,fz27,fz39,fz12,fz23,fz24,fz30,fz44,fz47,fz33],[4,327795376,98398096,595497498,11463183666,320,80,444781624,6109955200,610993868,435751818,1706825153,18210844,28221332,76374440,4027912596,5832678700]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz5,fz6,fz7,fz42,fz10,fz22,fz23,fz24,fz30,fz47,fz35],[4,327795376,98398096,557098340,1297939952,320,80,152748880,603256942,880533442,1390218728,145018835,18210844,463973150,835664924,880533442]⟩,⟨[fz0,fz1,fz16,fz17,fz6,fz10,fz11,fz27,fz22,fz23,fz24,fz79,fz30,fz44,fz51,fz37,fz38],[180,14750791920,4427914320,8092135595,3600,39624004890,5255506890,7221935610,33356193840,862054000,819487980,1983155914,20878791750,462115929,82861126440,14400,120345580920]⟩,⟨[fz0,fz1,fz16,fz3,fz6,fz7,fz8,fz9,fz10,fz11,fz12,fz24,fz37,fz40,fz48,fz49],[2,163897688,49199048,591768442,40,76374440,138637801,45935818,69642345,138638250,370624376,9105422,160,1298366466,405071694,127794792]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz10,fz27,fz39,fz24,fz30,fz44,fz33,fz45,fz37,fz40,fz50],[2,163897688,49199048,515624658,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,2916339350,3413650306,160,435751978,1399694008]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz10,fz27,fz39,fz24,fz30,fz44,fz51,fz33,fz37,fz40,fz52],[2,163897688,49199048,515624658,2535817436,40,440266721,3054977600,225624094,9105422,231986575,38187220,1399694008,2916339350,160,435751978,3413650306]⟩,⟨[fz0,fz1,fz16,fz3,fz5,fz6,fz7,fz8,fz9,fz10,fz11,fz12,fz24,fz41,fz48,fz49],[2,163897688,49199048,591768442,1298366466,40,76374440,138637801,45935818,69642345,138638250,370624376,9105422,1298366306,405071694,127794792]⟩]
private theorem fzk1:FQC.allOk 16 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz0,fz1,fz16,fz17,fz3,fz5,fz6,fz10,fz27,fz39,fz12,fz24,fz30,fz44,fz33,fz45,fz50],[2,163897688,49199048,297748749,2317941527,160,40,222390812,3054977600,305496934,217875909,9105422,14110666,38187220,2916339350,3413650306,1399694008]⟩,⟨[fz0,fz1,fz16,fz17,fz3,fz5,fz6,fz10,fz27,fz39,fz12,fz24,fz30,fz44,fz51,fz33,fz52],[2,163897688,49199048,297748749,2317941527,160,40,222390812,3054977600,305496934,217875909,9105422,14110666,38187220,1399694008,2916339350,3413650306]⟩,⟨[fz0,fz1,fz16,fz18,fz34,fz3,fz19,fz5,fz6,fz10,fz11,fz39,fz23,fz24,fz79,fz30,fz69],[6,491693064,147597144,983977746,2339915620,2641601532,1145616600,480,120,1320800163,415914750,867808382,667898306,27316266,76374440,695959725,5414297106]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz7,fz42,fz9,fz10,fz55,fz23,fz24,fz79,fz30,fz35,fz46,fz48],[98,8030986712,2410753352,7840,1960,2490758576,12410345245,18325467866,21573069329,6257944920,2606477078,446165678,417196328,11367342175,25461564415,36321188848,38618347878]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz5,fz6,fz9,fz10,fz24,fz30,fz44,fz51,fz35,fz75,fz46,fz52],[2,163897688,49199048,305496934,2310193342,160,40,225624094,440266721,9105422,231986575,38187220,1399694008,138638250,3054977600,435751818,3413650306]⟩,⟨[fz0,fz55,fz35,fz77],[0,1,1,1]⟩,⟨[fz0,fz1,fz16,fz17,fz6,fz10,fz27,fz22,fz23,fz24,fz79,fz30,fz44,fz51,fz35,fz37,fz38],[180,14750791920,4427914320,8092135595,3600,39624004890,7221935610,33356193840,862054000,819487980,1983155914,20878791750,462115929,82861126440,5255506890,14400,120345580920]⟩,⟨[fz0,fz1,fz16,fz34,fz6,fz26,fz7,fz10,fz39,fz24,fz30,fz44,fz51,fz35,fz76,fz37,fz40],[100,8194884400,2459952400,17247107135,2000,29258932840,3413650306,22013336050,19815330465,455271100,11599328750,202535847,1711694280,6931912500,13056065080,8000,64215322486]⟩,⟨[fz0,fz1,fz16,fz34,fz5,fz6,fz26,fz7,fz10,fz39,fz24,fz30,fz44,fz51,fz35,fz76,fz41],[100,8194884400,2459952400,17247107135,64215322486,2000,29258932840,3413650306,22013336050,19815330465,455271100,11599328750,202535847,1711694280,6931912500,13056065080,64215314486]⟩,⟨[fz0,fz1,fz16,fz17,fz6,fz26,fz10,fz27,fz12,fz22,fz23,fz24,fz79,fz30,fz71,fz37,fz38],[30,2458465320,737985720,1704989470,600,15456298770,4852165185,2079573750,1751835630,3807530010,4308823010,136581330,188005904,1727962995,290799444,2400,29486457510]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz7,fz10,fz27,fz39,fz23,fz24,fz30,fz71,fz37,fz40,fz33],[40,3277953760,983980960,7186963415,28701752960,800,1250211898,8805334420,9704691570,7638011625,747410550,182108440,4639731500,138638451,3200,34969489418,6931926570]⟩,⟨[fz0,fz1,fz16,fz18,fz3,fz6,fz7,fz10,fz39,fz22,fz24,fz30,fz37,fz40,fz35,fz47],[2,163897688,49199048,80383136,603256942,40,76374440,440266721,11488500,405071694,9105422,231986575,160,904783272,138638250,127794792]⟩,⟨[fz0,fz1,fz16,fz34,fz3,fz6,fz7,fz10,fz55,fz39,fz24,fz79,fz30,fz37,fz40,fz35,fz48],[10,819488440,245995240,1703314535,4402669220,200,333949153,2201333605,239615235,2002929225,45527110,15974349,1159932875,800,8712461633,932806485,2344845450]⟩,⟨[fz0,fz1,fz16,fz34,fz6,fz26,fz7,fz10,fz39,fz24,fz30,fz71,fz37,fz40,fz35,fz51,fz52],[50,4097442200,1229976200,9377624745,1000,17645751130,1405196682,11006668025,9153594055,227635550,5799664375,252082159,4000,22757178642,3465956250,6888416560,10039780370]⟩,⟨[fz0,fz1,fz16,fz3,fz5,fz6,fz7,fz8,fz9,fz10,fz27,fz12,fz23,fz24,fz71,fz41,fz33],[40,3277953760,983980960,21063741335,20144514378,800,1250211898,2772756020,225524105,1392846900,9704691570,7412487520,747410550,182108440,138638451,20144511178,6931926570]⟩,⟨[fz0,fz1,fz16,fz17,fz18,fz5,fz6,fz7,fz42,fz10,fz22,fz23,fz24,fz30,fz35,fz47],[4,327795376,98398096,557098340,1297939952,320,80,152748880,603256942,880533442,1390218728,145018835,18210844,463973150,880533442,835664924]⟩,⟨[fz0,fz1,fz16,fz5,fz6,fz7,fz8,fz42,fz9,fz10,fz55,fz12,fz24,fz79,fz41,fz35,fz48],[20,1638976880,491990480,5212955756,400,667898306,1386378010,2399739995,299614690,696423450,479230470,3706243760,91054220,31948698,5212954156,4265352965,4689690900]⟩,⟨[fz0,fz1,fz16,fz34,fz5,fz6,fz26,fz7,fz10,fz39,fz24,fz30,fz71,fz41,fz35,fz51,fz52],[50,4097442200,1229976200,9377624745,22757178642,1000,17645751130,1405196682,11006668025,9153594055,227635550,5799664375,252082159,22757174642,3465956250,6888416560,10039780370]⟩,⟨[fz0,fz18,fz39,fz80,fz81,fz82],[0,4,4,4,1,4]⟩,⟨[fz0,fz1,fz16,fz83,fz2,fz84,fz5,fz6,fz7,fz8,fz11,fz80,fz85,fz46,fz86,fz87],[1,81948844,24599524,68332659,348863669,138638451,80,20,38187220,104140073,69319125,161681033,4552711,370624376,440266721,139947438]⟩,⟨[fz0,fz1,fz16,fz83,fz2,fz5,fz6,fz7,fz88,fz89,fz27,fz80,fz81,fz85,fz46,fz90,fz91],[2,163897688,49199048,416560194,417832462,160,40,76374440,603256540,277276902,138638250,603256942,69973719,9105422,741248752,208280146,138638250]⟩,⟨[fz0,fz1,fz16,fz2,fz5,fz6,fz7,fz8,fz11,fz92,fz80,fz81,fz85,fz63,fz86,fz93],[2,163897688,49199048,417832462,160,40,76374440,208280146,138638250,277276902,603256942,69973719,9105422,186694948,880533442,416560194]⟩,⟨[fz189,fz190,fz83,fz2,fz18,fz95,fz96,fz7,fz10,fz20,fz11,fz55,fz191,fz192,fz81,fz193,fz194],[15,143318550,1086384930,1624816131,324315092,667356903,1147013433,264365895,543193215,59392415,1146396139,1146396139,463363650,1529395803,216786870,25742385,1205788554]⟩,⟨[fz202,fz8,fz83,fz2,fz18,fz19,fz95,fz96,fz1,fz203,fz20,fz204,fz109,fz7,fz205,fz206,fz207],[30,926727300,2172769860,3249632262,648630184,2292792278,540689940,1500003000,528731790,1086386430,118784830,2132064306,794023866,286637100,602894277,51484770,602894277]⟩,⟨[fz202,fz8,fz83,fz2,fz18,fz19,fz95,fz96,fz1,fz203,fz20,fz204,fz109,fz211,fz212,fz213,fz207],[30,926727300,2172769860,3249632262,648630184,2292792278,540689940,1500003000,528731790,1086386430,118784830,2132064306,794023866,602894277,286637100,51484770,602894277]⟩,⟨[fz202,fz8,fz83,fz2,fz18,fz19,fz95,fz96,fz1,fz203,fz20,fz204,fz109,fz217,fz212,fz218,fz207],[30,926727300,2172769860,3249632262,648630184,2292792278,540689940,1500003000,528731790,1086386430,118784830,2132064306,794023866,602894277,286637100,51484770,602894277]⟩,⟨[fz202,fz83,fz2,fz18,fz19,fz95,fz96,fz1,fz67,fz203,fz123,fz223,fz109,fz224,fz115,fz225,fz207],[3,178054768,309274339,21606761,217624380,54068994,150000300,52873179,3586769,108638643,39222218,92672730,71557943,28663710,258812499,5148477,54406095]⟩]
private theorem fzk2:FQC.allOk 16 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz94,fz16,fz83,fz2,fz18,fz95,fz96,fz6,fz7,fz8,fz10,fz20,fz11,fz97,fz98,fz99,fz100,fz101],[2,49199048,416560094,491722068,210556564,175583014,175583174,40,76374440,142222355,66057791,249472620,138638250,163897688,752673942,9105422,279894876,249472620]⟩,⟨[fz94,fz16,fz83,fz2,fz95,fz96,fz6,fz7,fz10,fz102,fz20,fz11,fz27,fz97,fz98,fz81,fz99,fz103],[2,49199048,416560094,325406988,92425474,92425634,40,76374440,208280146,325332749,46213467,92424783,46213467,163897688,1085304102,243894363,9105422,695682576]⟩,⟨[fz94,fz16,fz83,fz2,fz18,fz95,fz96,fz6,fz7,fz8,fz67,fz20,fz11,fz97,fz98,fz81,fz99,fz101],[10,245995240,2082800470,3018400092,3012046952,1157809946,1157810746,200,381872200,1041400730,1858475974,2087047728,693191250,819488440,2643790206,349868595,45527110,2087047728]⟩,⟨[fz94,fz16,fz83,fz2,fz95,fz96,fz6,fz7,fz10,fz102,fz20,fz11,fz27,fz97,fz98,fz81,fz99,fz103],[2,49199048,416560094,325406988,92425474,92425634,40,76374440,208280146,325332749,46213467,92424783,46213467,163897688,1085304102,243894363,9105422,695682576]⟩,⟨[fz94,fz16,fz83,fz2,fz95,fz96,fz6,fz7,fz10,fz102,fz20,fz11,fz27,fz97,fz104,fz105,fz106,fz107],[2,49199048,26938568,1021089564,92425474,92425634,40,76374440,208280146,325332749,46213467,92424783,46213467,163897688,306061050,389621526,3787283,9105422]⟩,⟨[fz94,fz1,fz17,fz2,fz5,fz6,fz7,fz10,fz102,fz20,fz27,fz119,fz108,fz109,fz121,fz115,fz118,fz122],[1,81948844,47136458,602969485,80,20,38187220,104140073,24029200,69319125,69319125,92424783,(-100000200),46212817,234979369,24599524,4552711,347841288]⟩,⟨[fz94,fz1,fz2,fz4,fz5,fz6,fz7,fz10,fz89,fz123,fz11,fz108,fz109,fz124,fz121,fz125,fz126],[5,409744220,1511323275,22968159,400,100,190936100,520700365,118532640,1041400235,346595625,(-289595724),145616887,635327166,1174896845,122997620,22763555]⟩,⟨[fz94,fz128,fz121],[0,1,1]⟩,⟨[fz94,fz18,fz34,fz19,fz95,fz96,fz98,fz137,fz138,fz139],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz94,fz18,fz34,fz19,fz95,fz96,fz98,fz137,fz138,fz140],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz94,fz1,fz83,fz18,fz95,fz96,fz6,fz7,fz10,fz20,fz11,fz98,fz141,fz137,fz138,fz142,fz14,fz143],[6,491693064,315312714,2187869334,1921277698,52543042,120,229123320,624840438,463973150,415914750,1386805222,934367568,730560406,(-1398340718),343455005,147597144,27316266]⟩,⟨[fz94,fz1,fz16,fz83,fz18,fz95,fz6,fz7,fz8,fz67,fz20,fz11,fz98,fz141,fz138,fz144,fz145,fz146],[8,655590752,196796192,367873910,3716096180,2596732292,160,305497760,833120584,940742204,1487625324,554553000,3692148628,1298366466,(-2785991790),449182833,36421688,1860589346]⟩,⟨[fz94,fz1,fz16,fz83,fz2,fz95,fz96,fz6,fz7,fz8,fz27,fz138,fz121,fz144,fz145,fz147,fz86,fz46],[1,81948844,24599524,208280047,579863907,23106362,23106442,20,38187220,104140073,69319125,69319125,373617619,(-13446829),4552711,463373163,440266721,278198608]⟩,⟨[fz94,fz1,fz16,fz83,fz2,fz95,fz96,fz6,fz7,fz8,fz11,fz98,fz138,fz144,fz145,fz86,fz63,fz77],[10,819488440,245995240,2082800470,3018400092,1157809946,1157810746,200,381872200,1041400730,693191250,1824301766,(-2087047728),328904873,45527110,4402667210,(-924999224),(-2087047728)]⟩,⟨[fz94,fz1,fz16,fz83,fz2,fz18,fz95,fz96,fz6,fz7,fz88,fz27,fz98,fz138,fz144,fz145,fz90,fz91],[10,819488440,245995240,2082800470,3018400092,924999224,1157809946,1157810746,200,381872200,4402667210,693191250,1824301766,(-2087047728),328904873,45527110,1041400730,2780238978]⟩,⟨[fz94,fz1,fz83,fz2,fz18,fz95,fz6,fz7,fz8,fz10,fz20,fz11,fz98,fz141,fz138,fz148,fz14,fz116],[10,819488440,924989724,1860589346,1854236206,2315620692,200,381872200,233922598,807478132,929236982,693191250,1824301766,1157810746,(-2087047728),328904873,245995240,45527110]⟩,⟨[fz94,fz18,fz19,fz95,fz96,fz98,fz138,fz149,fz150,fz38],[0,8,6,2,2,12,(-6),1,10,6]⟩,⟨[fz94,fz18,fz34,fz19,fz95,fz96,fz98,fz138,fz149,fz151],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fz94,fz1,fz16,fz83,fz34,fz5,fz6,fz7,fz8,fz11,fz121,fz149,fz152,fz40,fz153,fz86,fz154],[1,81948844,24599524,208280047,370624376,80,20,38187220,104140073,69319125,234979369,(-25000050),4552711,1019807529,440266922,440266721,138638451]⟩,⟨[fz94,fz18,fz34,fz95,fz96,fz149,fz150,fz155],[0,14,6,2,2,1,4,6]⟩,⟨[fz94,fz18,fz34,fz98,fz119,fz156,fz150,fz91],[0,3,2,4,1,1,6,3]⟩,⟨[fz94,fz83,fz157,fz158],[0,1,1,1]⟩,⟨[fz94,fz1,fz16,fz2,fz5,fz6,fz7,fz8,fz11,fz121,fz149,fz152,fz157,fz46,fz86,fz159,fz154],[1,81948844,24599524,649183153,80,20,38187220,104140073,69319125,234979369,(-25000050),4552711,231986875,370624376,440266721,208280047,138638451]⟩,⟨[fz94,fz1,fz16,fz2,fz18,fz95,fz96,fz6,fz7,fz8,fz27,fz138,fz121,fz149,fz152,fz86,fz159,fz155],[1,81948844,24599524,197224233,231987624,150652920,150653000,20,38187220,104140073,69319125,69319125,373617619,50326450,4552711,440266721,208280047,382639674]⟩,⟨[fz94,fz1,fz16,fz83,fz2,fz18,fz95,fz96,fz6,fz7,fz88,fz27,fz98,fz138,fz149,fz152,fz90,fz91],[10,819488440,245995240,2082800470,3018400092,924999224,1157809946,1157810746,200,381872200,4402667210,693191250,1824301766,(-2087047728),328904873,45527110,1041400730,2780238978]⟩,⟨[fz94,fz98,fz138,fz149,fz77,fz160,fz161],[0,12,(-6),1,(-6),2,10]⟩,⟨[fz94,fz1,fz16,fz83,fz2,fz5,fz6,fz7,fz8,fz11,fz138,fz121,fz149,fz152,fz63,fz77,fz86,fz162],[1,81948844,24599524,208280047,649183153,80,20,38187220,104140073,69319125,138638451,512256271,(-25000050),4552711,370624376,138638451,440266721,578905373]⟩,⟨[fz94,fz1,fz17,fz2,fz5,fz6,fz7,fz20,fz11,fz27,fz156,fz138,fz121,fz163,fz14,fz164,fz46,fz25],[54,4425237576,732130564,3804434241,4320,1080,1749689661,6883400248,3441700124,301532626,10417152007,26231689494,23483656886,(-4474204890),1328374296,245846394,13130316056,312420219]⟩,⟨[fz94,fz83,fz18,fz34,fz19,fz98,fz156,fz165],[0,5,3,3,3,4,1,6]⟩,⟨[fz94,fz1,fz18,fz5,fz6,fz10,fz11,fz119,fz138,fz166,fz121,fz163,fz14,fz164,fz30,fz167,fz168,fz65],[4,327795376,4036602659,320,80,880533442,277276500,1592615127,2627910145,981621259,6195737766,(-863744600),98398096,18210844,463973150,76374440,2425735315,1864165745]⟩,⟨[fz94,fz1,fz6,fz10,fz11,fz156,fz138,fz121,fz163,fz14,fz164,fz46,fz30,fz169,fz170,fz167,fz37,fz38],[18,1475079192,360,3962400489,1247744250,3305755758,14798504196,20603614002,(-3886850700),442791432,81948798,6042014698,2087879175,815163052,629224070,343684980,1440,13925186380]⟩,⟨[fz94,fz1,fz6,fz7,fz10,fz11,fz119,fz138,fz121,fz163,fz14,fz164,fz46,fz30,fz169,fz168,fz37,fz40],[2,163897688,40,76374440,440266721,138638250,186696848,138638451,747235640,(-50000100),49199048,9105422,554551904,231986575,138638451,741895393,160,1485063314]⟩]
private theorem fzk3:FQC.allOk 17 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz94,fz1,fz83,fz2,fz18,fz19,fz5,fz6,fz7,fz10,fz20,fz11,fz98,fz108,fz109,fz14,fz110,fz111,fz112],[15,1229232660,3124200705,4527598938,2547431711,1970638717,1200,300,572808300,1562101095,1159932875,1039786875,2736452649,(-1500003000),1736716119,368992860,782642898,68290665,782642898]⟩,⟨[fz94,fz1,fz83,fz2,fz5,fz6,fz7,fz10,fz102,fz20,fz11,fz27,fz98,fz108,fz109,fz14,fz110,fz111,fz113],[2,163897688,416560094,325406828,160,40,76374440,208280146,325332749,46213467,92424783,46213467,921406414,(-200000400),92425634,49199048,347841288,9105422,347841288]⟩,⟨[fz94,fz1,fz83,fz2,fz18,fz19,fz5,fz6,fz7,fz10,fz20,fz11,fz98,fz108,fz109,fz114,fz115,fz116,fz112],[15,1229232660,3124200705,4527598938,2547431711,1970638717,1200,300,572808300,1562101095,1159932875,1039786875,2736452649,(-1500003000),1736716119,782642898,368992860,68290665,782642898]⟩,⟨[fz94,fz1,fz83,fz2,fz5,fz6,fz7,fz10,fz102,fz20,fz11,fz27,fz98,fz108,fz109,fz114,fz115,fz116,fz113],[2,163897688,416560094,325406828,160,40,76374440,208280146,325332749,46213467,92424783,46213467,921406414,(-200000400),92425634,347841288,49199048,9105422,347841288]⟩,⟨[fz94,fz1,fz83,fz2,fz18,fz19,fz5,fz6,fz7,fz10,fz20,fz11,fz98,fz108,fz109,fz117,fz115,fz118,fz112],[15,1229232660,3124200705,4527598938,2547431711,1970638717,1200,300,572808300,1562101095,1159932875,1039786875,2736452649,(-1500003000),1736716119,782642898,368992860,68290665,782642898]⟩,⟨[fz94,fz1,fz83,fz96,fz6,fz7,fz10,fz102,fz20,fz27,fz98,fz119,fz108,fz109,fz117,fz115,fz118,fz113,fz120],[2,163897688,1111666214,160,40,76374440,208280146,48058400,138638250,138638250,1941919522,184849566,(-200000080),92425474,602969565,49199048,9105422,602969565,510256554]⟩,⟨[fz94,fz83,fz2,fz18,fz19,fz5,fz6,fz7,fz9,fz10,fz20,fz11,fz97,fz108,fz109,fz127,fz128,fz129,fz112],[3,528577857,963277158,432476515,336370373,240,60,114561660,96262284,312420219,231986575,207957375,245846532,(-300000600),328090767,73798572,677622321,13658133,142089237]⟩,⟨[fz94,fz83,fz2,fz5,fz6,fz7,fz10,fz20,fz123,fz11,fz27,fz108,fz109,fz124,fz127,fz128,fz129,fz113,fz130],[7,264602298,1717371777,560,140,267310540,728980511,143515998,1193358031,341717877,143515998,(-700001400),323489719,578447879,172196668,254952537,31868977,331541553,(-573641908)]⟩,⟨[fz94,fz83,fz2,fz5,fz6,fz7,fz88,fz10,fz20,fz27,fz108,fz109,fz127,fz129,fz113,fz131,fz132,fz46,fz133],[3,624840141,488110242,240,60,114561660,72087600,312420219,207957375,207957375,(-300000600),138638451,73798572,13658133,521761932,(-27316529),81948844,349361949,379672695]⟩,⟨[fz94,fz17,fz2,fz3,fz4,fz5,fz6,fz7,fz10,fz123,fz11,fz108,fz129,fz131,fz132,fz46,fz134,fz135],[6,142239168,1671348762,556489827,138638451,480,120,229123320,624840438,1391919450,415914750,(-45447396),27316266,(-54633058),163897688,2223746256,147597144,136581330]⟩,⟨[fz94,fz83,fz2,fz95,fz96,fz6,fz7,fz8,fz11,fz108,fz127,fz129,fz113,fz131,fz132,fz63,fz86,fz133],[3,624840141,488110482,138638211,138638451,60,114561660,312420219,207957375,(-22723698),73798572,13658133,521761932,(-27316529),81948844,557319324,1320800163,379672695]⟩,⟨[fz94,fz83,fz2,fz95,fz96,fz6,fz7,fz8,fz11,fz108,fz129,fz131,fz132,fz63,fz86,fz64,fz134,fz135],[3,624840141,1531634346,138638211,138638451,60,114561660,312420219,207957375,(-22723698),13658133,(-27316529),81948844,557319324,1320800163,1043523864,73798572,68290665]⟩,⟨[fz94,fz83,fz2,fz5,fz6,fz7,fz10,fz20,fz123,fz11,fz27,fz97,fz108,fz109,fz124,fz127,fz129,fz113,fz136],[7,264602298,1717371777,560,140,267310540,728980511,143515998,1193358031,341717877,143515998,318689371,(-700001400),323489719,578447879,172196668,31868977,331541553,254952537]⟩]
private theorem fzk4:FQC.allOk 18 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz94,fz1,fz5,fz6,fz7,fz10,fz11,fz119,fz138,fz121,fz163,fz14,fz164,fz46,fz30,fz169,fz168,fz41],[2,163897688,1485063314,40,76374440,440266721,138638250,186696848,138638451,747235640,(-50000100),49199048,9105422,554551904,231986575,138638451,741895393,1485063154]⟩,⟨[fz94,fz1,fz83,fz6,fz10,fz11,fz156,fz138,fz121,fz163,fz14,fz164,fz46,fz30,fz171,fz37,fz38,fz158],[6,491693064,5654459954,120,1320800163,415914750,2950382302,7705530306,5019407618,(-1295616900),147597144,27316266,4514979456,695959725,114561660,480,5185170828,2772695574]⟩,⟨[fz94,fz1,fz2,fz6,fz7,fz10,fz27,fz138,fz172,fz121,fz163,fz14,fz164,fz46,fz30,fz173,fz37,fz159],[30,2458465320,22867482602,600,1145616600,6604000815,2079573750,2079573750,415915956,12872192394,(-750001500),737985720,136581330,13854513976,3479798625,2735782696,2400,13623917586]⟩,⟨[fz94,fz83,fz46,fz173,fz40],[0,3,1,1,2]⟩,⟨[fz94,fz83,fz5,fz46,fz173,fz41],[0,3,2,1,1,2]⟩,⟨[fz94,fz1,fz18,fz34,fz5,fz6,fz10,fz27,fz119,fz156,fz138,fz121,fz163,fz14,fz164,fz30,fz174,fz175],[2,163897688,4137059118,598831010,160,40,440266721,138638250,4279476860,1524270312,4976532344,4325942178,(-813744500),49199048,9105422,231986575,116789042,76374440]⟩,⟨[fz94,fz1,fz18,fz34,fz5,fz6,fz10,fz27,fz119,fz156,fz138,fz121,fz163,fz14,fz164,fz30,fz174,fz175],[2,163897688,4137059118,598831010,160,40,440266721,138638250,4279476860,1524270312,4976532344,4325942178,(-813744500),49199048,9105422,231986575,116789042,76374440]⟩,⟨[fz94,fz1,fz83,fz34,fz5,fz6,fz8,fz176,fz11,fz138,fz166,fz121,fz163,fz14,fz164,fz63,fz77,fz86],[3,245846532,510278481,2946511774,240,60,312420219,114561660,207957375,448005500,1342649773,1600949107,(-304123470),73798572,13658133,(-7205237738),333443840,1320800163]⟩,⟨[fz94,fz1,fz16,fz5,fz6,fz7,fz176,fz20,fz11,fz27,fz119,fz156,fz138,fz121,fz177,fz178,fz46,fz25],[1188,97355226672,29224234512,95040,23760,35771233659,2721938883,151434805456,72995463845,9355656655,27901940901,238250473764,609760435464,545674466244,103876385346,5408620668,260965012331,6873244818]⟩,⟨[fz94,fz1,fz16,fz18,fz34,fz5,fz6,fz10,fz11,fz138,fz166,fz121,fz177,fz178,fz30,fz169,fz170,fz167],[18,1475079192,442791432,21106196154,11721350648,1440,360,3962400489,1247744250,8186992680,3305755758,20603614002,3886850700,81948798,2087879175,1917081638,2833061242,343684980]⟩,⟨[fz94,fz1,fz16,fz83,fz5,fz6,fz176,fz10,fz27,fz138,fz172,fz121,fz177,fz178,fz46,fz30,fz173,fz171],[132,10817247408,3247137168,210447371874,10560,2640,423032738,29057603586,9150124500,(-13515244272),35084464344,144324645540,27234473586,600957852,148830141004,15311113950,53730920352,2308840151]⟩,⟨[fz94,fz1,fz16,fz18,fz34,fz5,fz6,fz10,fz27,fz119,fz156,fz138,fz121,fz177,fz178,fz30,fz174,fz175],[2,163897688,49199048,4137059118,598831010,160,40,440266721,138638250,4279476860,1524270312,4976532344,4325942178,813744500,9105422,231986575,116789042,76374440]⟩,⟨[fz94,fz1,fz16,fz18,fz34,fz5,fz6,fz10,fz27,fz119,fz156,fz138,fz121,fz177,fz178,fz30,fz174,fz175],[2,163897688,49199048,4137059118,598831010,160,40,440266721,138638250,4279476860,1524270312,4976532344,4325942178,813744500,9105422,231986575,116789042,76374440]⟩,⟨[fz94,fz1,fz16,fz83,fz34,fz5,fz6,fz8,fz176,fz11,fz138,fz166,fz121,fz177,fz178,fz63,fz77,fz86],[3,245846532,73798572,510278481,2946511774,240,60,312420219,114561660,207957375,448005500,1342649773,1600949107,304123470,13658133,(-7205237738),333443840,1320800163]⟩,⟨[fz94,fz1,fz16,fz83,fz18,fz5,fz6,fz176,fz10,fz20,fz11,fz119,fz156,fz138,fz166,fz121,fz107,fz179],[3,245846532,73798572,3456790255,3479211408,240,60,114561660,312420219,231986575,207957375,3511942189,565430415,1578866330,211788943,1600949107,13658133,304123470]⟩,⟨[fz94,fz16,fz83,fz2,fz95,fz6,fz7,fz67,fz10,fz20,fz11,fz156,fz141,fz138,fz166,fz180,fz130,fz181],[21,516590004,2307141203,6113767698,2100002520,420,801931620,2651287497,2186941533,2507668524,1455701625,1016737684,1050002100,(-507457572),268858743,(-1868224855),(-1720925724),95606931]⟩,⟨[fz94,fz16,fz83,fz2,fz95,fz6,fz7,fz67,fz10,fz20,fz11,fz156,fz141,fz138,fz166,fz131,fz132,fz181],[21,516590004,2307141203,6113767698,2100002520,420,801931620,2651287497,2186941533,2507668524,1455701625,1016737684,1050002100,(-507457572),268858743,(-1294582947),573641908,95606931]⟩,⟨[fz94,fz16,fz83,fz2,fz95,fz6,fz7,fz67,fz10,fz20,fz11,fz156,fz141,fz138,fz166,fz182,fz136,fz181],[21,516590004,2307141203,6113767698,2100002520,420,801931620,2651287497,2186941533,2507668524,1455701625,1016737684,1050002100,(-507457572),268858743,147299131,1720925724,95606931]⟩]
private theorem fzk5:FQC.allOk 17 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz183,fz184,fz2,fz3,fz95,fz96,fz8,fz67,fz185,fz123,fz12,fz80,fz1,fz7],[2,61781820,320770871,121790232,35390318,99344522,35248786,210614151,72425762,55331731,89519693,1311356,19109140,3432318]⟩,⟨[fz183,fz184,fz186,fz17,fz2,fz3,fz5,fz8,fz185,fz21,fz22,fz61,fz23,fz187],[2,61781820,19109140,143357313,301581271,156730007,63954204,35248786,72425762,11878483,288208737,9824829,19109238,3432318]⟩,⟨[fz183,fz184,fz186,fz2,fz5,fz96,fz8,fz185,fz89,fz39,fz92,fz80,fz81,fz188],[2,61781820,19109140,289702688,5460629,58493575,35248786,72425762,23756966,144851424,98795875,227102065,28904916,3432318]⟩]
private theorem fzk6:FQC.allOk 13 fzc6=true:=by decide +kernel
@[reducible] private noncomputable def fzc7:List FQC.C:=[⟨[fz195,fz186,fz83,fz2,fz34,fz95,fz96,fz8,fz185,fz102,fz196,fz197,fz81,fz198,fz199],[2,19109140,144851324,264743366,155282420,35390318,99344522,35248786,72425762,23756966,61781820,418281850,95893169,3432318,267953012]⟩,⟨[fz195,fz186,fz2,fz34,fz95,fz96,fz8,fz185,fz102,fz196,fz119,fz200,fz105,fz106,fz201],[2,19109140,532696378,149804906,35390318,99344522,35248786,72425762,23756966,61781820,5477514,117624174,150328838,327839,3432318]⟩,⟨[fz195,fz184,fz83,fz2,fz95,fz96,fz8,fz185,fz102,fz119,fz108,fz221,fz215,fz220,fz122],[1,30890910,16090366,266348189,17695159,49672261,17624393,36212881,11878483,77641210,(-655678),89702997,9554570,1716159,133976506]⟩,⟨[fz195,fz184,fz2,fz3,fz95,fz96,fz8,fz67,fz185,fz123,fz108,fz124,fz221,fz136,fz222],[2,61781820,232562634,33581995,35390318,99344522,35248786,121094358,72425762,144851324,(-1311356),89519693,179405994,19109140,3432318]⟩,⟨[fz195,fz226,fz221],[0,1,1]⟩,⟨[fz195,fz18,fz34,fz95,fz96,fz149,fz153,fz241],[0,28,12,4,4,(-1),4,12]⟩,⟨[fz195,fz184,fz186,fz83,fz34,fz5,fz8,fz19,fz221,fz149,fz242,fz40,fz153,fz86,fz243],[4,123563640,38218280,289702648,1152834948,127908408,70497572,144851524,358811988,49016583,6864636,2375821588,337216980,337216980,596067132]⟩,⟨[fz195,fz184,fz186,fz18,fz95,fz96,fz8,fz19,fz119,fz221,fz149,fz242,fz159,fz86,fz244],[8,247127280,76436560,4781405668,1142592564,1398409380,140995144,289703048,1493438044,717623976,(-251569179),13729272,2072843340,674433960,3003093876]⟩,⟨[fz195,fz184,fz186,fz17,fz2,fz5,fz8,fz19,fz221,fz149,fz242,fz159,fz46,fz86,fz245],[4,123563640,38218280,47514332,1222986640,127908408,70497572,144851524,358811988,49016583,6864636,337216980,1152834948,337216980,596067132]⟩]
private theorem fzk7:FQC.allOk 14 fzc7=true:=by decide +kernel
@[reducible] private noncomputable def fzc8:List FQC.C:=[⟨[fz195,fz184,fz83,fz2,fz95,fz96,fz8,fz67,fz185,fz102,fz197,fz108,fz1,fz208,fz209,fz210],[1,30890910,72425662,54730473,17695159,49672261,17624393,77641210,36212881,89519693,178250015,(-655678),9554570,66988253,1716159,66988253]⟩,⟨[fz195,fz184,fz83,fz2,fz95,fz96,fz8,fz67,fz185,fz102,fz197,fz108,fz214,fz215,fz216,fz210],[1,30890910,72425662,54730473,17695159,49672261,17624393,77641210,36212881,89519693,178250015,(-655678),66988253,9554570,1716159,66988253]⟩,⟨[fz195,fz184,fz83,fz95,fz96,fz8,fz185,fz102,fz197,fz119,fz108,fz219,fz215,fz220,fz210,fz120],[2,61781820,564877110,35390318,99344522,35248786,72425762,23756966,885986762,155282420,(-1311356),266348189,19109140,3432318,266348189,264743366]⟩,⟨[fz195,fz83,fz2,fz95,fz96,fz8,fz67,fz185,fz123,fz108,fz124,fz227,fz226,fz228,fz210,fz229],[2,38959465,198980639,35390318,99344522,35248786,82134893,72425762,105891859,(-1311356),89519693,19109140,27458746,3432318,36270730,(-61781820)]⟩,⟨[fz195,fz83,fz2,fz95,fz96,fz8,fz88,fz185,fz108,fz227,fz228,fz210,fz230,fz231,fz46,fz232],[1,72425662,54730473,17695159,49672261,17624393,11878483,36212881,(-655678),9554570,1716159,66988253,(-3432403),10296970,89519693,48852888]⟩,⟨[fz195,fz2,fz3,fz4,fz5,fz8,fz67,fz185,fz123,fz108,fz228,fz230,fz231,fz46,fz233,fz234],[2,168608430,73429427,49672261,63954204,35248786,121094358,72425762,144851324,(-1311356),3432318,(-6864806),20593940,576417474,19109140,17161590]⟩,⟨[fz195,fz83,fz2,fz95,fz96,fz8,fz19,fz108,fz227,fz228,fz210,fz230,fz231,fz63,fz86,fz232],[1,72425662,54730473,17695159,49672261,17624393,36212881,(-655678),9554570,1716159,66988253,(-3432403),10296970,89519693,84304245,48852888]⟩,⟨[fz195,fz83,fz2,fz95,fz96,fz8,fz19,fz108,fz228,fz230,fz231,fz63,fz86,fz64,fz233,fz234],[1,72425662,188706979,17695159,49672261,17624393,36212881,(-655678),1716159,(-3432403),10296970,89519693,84304245,133976506,9554570,8580795]⟩,⟨[fz195,fz83,fz2,fz95,fz96,fz8,fz67,fz185,fz123,fz196,fz108,fz124,fz227,fz228,fz210,fz235],[2,38959465,198980639,35390318,99344522,35248786,82134893,72425762,105891859,34323074,(-1311356),89519693,19109140,3432318,36270730,27458746]⟩,⟨[fz202,fz18,fz34,fz19,fz95,fz96,fz204,fz137,fz236,fz139],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz202,fz18,fz34,fz19,fz95,fz96,fz204,fz137,fz236,fz140],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz202,fz8,fz18,fz95,fz96,fz1,fz67,fz203,fz20,fz204,fz141,fz137,fz236,fz142,fz7,fz237],[2,61781820,158929747,257762520,32014076,35248786,59899897,72425762,27885621,166067896,144851324,59825689,(-172736945),38432600,19109140,3432318]⟩,⟨[fz202,fz8,fz238,fz18,fz95,fz1,fz67,fz203,fz20,fz204,fz119,fz141,fz236,fz144,fz239,fz146],[1,30890910,9554570,109377718,144888298,17624393,71667368,36212881,27848617,142859637,16007038,88432700,(-116281317),19216300,1716159,59825689]⟩,⟨[fz202,fz8,fz238,fz83,fz2,fz95,fz96,fz1,fz184,fz204,fz141,fz236,fz144,fz239,fz147,fz86],[8,247127280,76436560,42287138,435419516,857718816,39299316,140995144,289703048,356612340,537118158,(-537118158),88208337,13729272,176615118,674433960]⟩,⟨[fz202,fz8,fz238,fz83,fz2,fz18,fz95,fz96,fz1,fz88,fz204,fz236,fz144,fz239,fz240,fz91],[10,308909100,95545700,724256620,1083210754,176615118,444904602,764675622,176243930,843042450,710688102,(-803859036),132337311,17161590,362128810,803859036]⟩,⟨[fz202,fz8,fz17,fz2,fz18,fz95,fz96,fz1,fz203,fz20,fz204,fz141,fz236,fz148,fz7,fz213],[30,926727300,120022418,956839984,648630184,3627506084,1234588,528731790,1086386430,118784830,2132064306,2292792278,(-2411577108),397011933,286637100,51484770]⟩,⟨[fz202,fz83,fz18,fz19,fz95,fz204,fz141,fz236,fz149,fz158,fz38],[0,8,8,4,4,12,2,(-6),1,10,8]⟩,⟨[fz202,fz18,fz34,fz19,fz95,fz96,fz204,fz236,fz149,fz151],[0,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fz202,fz83,fz18,fz34,fz95,fz96,fz204,fz236,fz149,fz158,fz91],[0,10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fz202,fz8,fz238,fz83,fz2,fz18,fz95,fz96,fz1,fz88,fz204,fz236,fz149,fz246,fz240,fz91],[10,308909100,95545700,724256620,1083210754,176615118,444904602,764675622,176243930,843042450,710688102,(-803859036),132337311,17161590,362128810,803859036]⟩,⟨[fz202,fz8,fz238,fz2,fz5,fz1,fz184,fz119,fz236,fz247,fz149,fz246,fz159,fz63,fz77,fz86],[1,30890910,9554570,615658809,31977102,17624393,36212881,309912149,149016783,387736563,(-25000050),1716159,382337811,(-21703412),149016783,84304245]⟩,⟨[fz202,fz8,fz83,fz2,fz19,fz5,fz1,fz20,fz248,fz236,fz247,fz163,fz7,fz249,fz46,fz240],[2,61781820,17405387,229155509,28101415,63954204,35248786,56202830,127445937,298033566,265689378,(-50000100),19109140,3432318,520214644,72425762]⟩,⟨[fz202,fz18,fz34,fz19,fz204,fz248,fz236,fz169,fz151],[0,3,3,5,6,1,(-1),1,9]⟩,⟨[fz202,fz8,fz5,fz1,fz203,fz236,fz247,fz163,fz7,fz249,fz46,fz250,fz169,fz170,fz251,fz153],[4,123563640,127908408,70497572,168608490,1544777312,3448366612,(-723372073),38218280,6864636,541341628,23756966,933283992,611493320,2493487492,1881994292]⟩,⟨[fz202,fz8,fz83,fz2,fz19,fz5,fz1,fz203,fz236,fz247,fz163,fz7,fz249,fz46,fz250,fz252],[8,247127280,579405296,2445973280,337216980,255816816,140995144,337216980,(-337216980),43190016,182337411,76436560,13729272,2305669896,47513932,1529351244]⟩,⟨[fz202,fz83,fz248,fz236,fz247,fz163,fz46,fz173,fz251],[0,14,4,12,8,(-3),6,6,12]⟩,⟨[fz202,fz8,fz83,fz2,fz19,fz5,fz1,fz203,fz236,fz247,fz163,fz7,fz249,fz46,fz250,fz252],[8,247127280,579405296,2445973280,337216980,255816816,140995144,337216980,(-337216980),43190016,182337411,76436560,13729272,2305669896,47513932,1529351244]⟩,⟨[fz202,fz8,fz17,fz5,fz1,fz203,fz119,fz248,fz236,fz247,fz163,fz7,fz249,fz46,fz250,fz174],[2,61781820,211750122,63954204,35248786,84304245,23757226,211750182,466642056,265689378,(-50000100),19109140,3432318,552660248,11878483,168608490]⟩,⟨[fz202,fz8,fz17,fz5,fz1,fz203,fz119,fz248,fz236,fz247,fz163,fz7,fz249,fz46,fz250,fz174],[2,61781820,211750122,63954204,35248786,84304245,23757226,211750182,466642056,265689378,(-50000100),19109140,3432318,552660248,11878483,168608490]⟩,⟨[fz202,fz8,fz83,fz2,fz5,fz1,fz184,fz236,fz166,fz247,fz163,fz7,fz249,fz63,fz77,fz86],[1,30890910,72425662,178300723,31977102,17624393,36212881,21570846,127445937,132844689,(-25000050),9554570,1716159,(-221575011),21570846,84304245]⟩,⟨[fz202,fz8,fz238,fz83,fz2,fz5,fz1,fz67,fz203,fz20,fz248,fz236,fz166,fz247,fz177,fz253],[7,216236370,66881990,306975469,1048100896,223839714,123370751,63875348,253490167,49008243,200004165,551004252,492113229,929912823,175000350,12013113]⟩,⟨[fz202,fz8,fz238,fz83,fz2,fz5,fz1,fz67,fz203,fz20,fz248,fz236,fz166,fz247,fz254,fz179],[7,216236370,66881990,306975469,1048100896,223839714,123370751,63875348,253490167,49008243,200004165,551004252,492113229,929912823,12013113,175000350]⟩]
private theorem fzk8:FQC.allOk 15 fzc8=true:=by decide +kernel
@[reducible] private noncomputable def fzc9:List FQC.C:=[⟨[fz202,fz238,fz83,fz2,fz95,fz1,fz67,fz203,fz20,fz248,fz141,fz236,fz166,fz255,fz256,fz257],[7,66881990,73641669,571939210,476161686,123370751,63875348,253490167,49008243,83337265,350000700,(-148997148),142112529,(-219658747),(-216236370),12013113]⟩,⟨[fz202,fz238,fz83,fz2,fz95,fz1,fz67,fz203,fz20,fz248,fz141,fz236,fz166,fz258,fz259,fz257],[7,66881990,73641669,571939210,476161686,123370751,63875348,253490167,49008243,83337265,350000700,(-148997148),142112529,(-147579957),72078790,12013113]⟩,⟨[fz202,fz238,fz83,fz2,fz95,fz1,fz67,fz203,fz20,fz248,fz141,fz236,fz166,fz125,fz260,fz257],[7,66881990,73641669,571939210,476161686,123370751,63875348,253490167,49008243,83337265,350000700,(-148997148),142112529,3422377,216236370,12013113]⟩]
private theorem fzk9:FQC.allOk 15 fzc9=true:=by decide +kernel
private noncomputable def fy0:FQQ.RQ:=.lt (.k 160000) (.add (.add (.mul 15 (.add (.add (.v 1) (.v 2)) (.v 3))) (.mul 10 (.add (.v 4) (.v 2)))) (.v 3))
private noncomputable def fy1:FQQ.RQ:=.le (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.mul 2 (.v 7))) (.mul 4 (.sub (.add (.v 8) (.v 9)) (.v 6)))) (.mul 4 (.v 10))) (.k 0)
private noncomputable def fy2:FQQ.RQ:=.le (.v 6) (.v 5)
private noncomputable def fy3:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 11)) (.v 12)) (.k 3)) (.mul 2 (.v 13))
private noncomputable def fy4:FQQ.RQ:=.le (.add (.add (.add (.v 14) (.sub (.v 9) (.mul 2 (.v 6)))) (.mul 4 (.sub (.add (.v 7) (.v 10)) (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2))))) (.k 2097176)) (.mul 9 (.v 13))
private noncomputable def fy5:FQQ.RQ:=.eq (.v 11) (.add (.v 9) (.mul 2 (.v 15)))
private noncomputable def fy6:FQQ.RQ:=.eq (.v 16) (.add (.sub (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 15))) (.v 8)) (.v 5)) (.mul 2 (.v 10)))
private noncomputable def fy7:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 8)) (.v 9)) (.k 1)) (.add (.v 14) (.v 17))
private noncomputable def fy8:FQQ.RQ:=.le (.v 14) (.v 13)
private noncomputable def fy9:FQQ.RQ:=.le (.add (.add (.v 7) (.v 12)) (.k 5)) (.mul 2 (.v 13))
private noncomputable def fy10:FQQ.RQ:=.le (.k 0) (.v 4)
private noncomputable def fy11:FQQ.RQ:=.le (.k 0) (.v 18)
private noncomputable def fy12:FQQ.RQ:=.le (.k 0) (.v 12)
private noncomputable def fy13:FQQ.RQ:=.le (.k 0) (.v 1)
private noncomputable def fy14:FQQ.RQ:=.le (.k 0) (.v 19)
private noncomputable def fy15:FQQ.RQ:=.le (.add (.v 0) (.mul 4 (.v 2))) (.v 14)
private noncomputable def fy16:FQQ.RQ:=.le (.add (.add (.add (.v 7) (.v 12)) (.mul 3 (.v 3))) (.k 5)) (.mul 2 (.v 13))
private noncomputable def fy17:FQQ.RQ:=.le (.add (.add (.v 17) (.mul 2 (.v 3))) (.k 2)) (.v 13)
private noncomputable def fy18:FQQ.RQ:=.le (.add (.add (.v 7) (.mul 5 (.v 3))) (.k 5)) (.mul 2 (.v 13))
private noncomputable def fy19:FQQ.RQ:=.le (.add (.add (.add (.k 52) (.mul 8 (.v 16))) (.mul 16 (.v 8))) (.mul 28 (.v 3))) (.add (.add (.add (.mul 17 (.v 13)) (.mul 7 (.v 14))) (.mul 4 (.v 12))) (.mul 16 (.v 15)))
private noncomputable def fy20:FQQ.RQ:=.lt (.sub (.sub (.add (.add (.mul 1000000 (.v 13)) (.mul 2350477 (.v 4))) (.mul 1175133 (.v 20))) (.mul 1103560 (.v 18))) (.mul 85519 (.v 0))) (.k 286698000000)
private noncomputable def fy21:FQQ.RQ:=.le (.add (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2)) (.k 32)) (.sub (.v 9) (.mul 2 (.v 6)))
private noncomputable def fy22:FQQ.RQ:=.le (.add (.v 13) (.mul 3 (.add (.v 4) (.v 20)))) (.k 342400)
private noncomputable def fy23:FQQ.RQ:=.le (.add (.add (.add (.mul 2 (.v 10)) (.mul 3 (.sub (.v 9) (.mul 2 (.v 6))))) (.mul 2 (.v 4))) (.mul 2 (.v 20))) (.k 134500)
private noncomputable def fy24:FQQ.RQ:=.le (.mul 4 (.v 21)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.sub (.v 9) (.mul 2 (.v 6))) (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 8 (.k 0)))
private noncomputable def fy25:FQQ.RQ:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.v 4)) (.mul 305746660 (.v 20))) (.neg (.mul 288208737 (.v 18)))) (.mul 100000200 (.sub (.sub (.dv (.v 7) 2) (.mul 2 (.v 1))) (.add (.mul 2 (.v 2)) (.v 19))))) (.mul 133320828 (.sub (.sub (.sub (.sub (.add (.v 8) (.v 9)) (.v 6)) (.v 1)) (.add (.mul 2 (.v 2)) (.v 19))) (.v 2)))) (.neg (.mul 72425712 (.sub (.v 9) (.mul 2 (.v 6)))))) (.neg (.mul 49016583 (.sub (.add (.sub (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2)) (.v 10)) (.v 1)) (.v 2))))) (.mul 30890910 (.v 22))) (.mul 50 (.v 23))) (.mul 36212881 (.mul 2 (.v 2)))) (.neg (.mul 89702997 (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 17624393 (.dv (.sub (.v 5) (.v 6)) 2))) (.neg (.k 152873120))) (.mul 1716159 (.v 21)))
private noncomputable def fy26:FQQ.RQ:=.le (.mul 4 (.v 22)) (.add (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.v 9) (.mul 2 (.v 6))))
private noncomputable def fy27:FQQ.RQ:=.le (.mul 4 (.v 24)) (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.v 9) (.mul 2 (.v 6))))
private noncomputable def fy28:FQQ.RQ:=.le (.v 23) (.sub (.v 9) (.mul 2 (.v 6)))
private noncomputable def fy29:FQQ.RQ:=.lt (.k 15000) (.v 2)
private noncomputable def fy30:FQQ.RQ:=.le (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 3) (.v 4)) 2)) (.mul 2 (.v 5))) (.mul 4 (.sub (.add (.v 6) (.v 7)) (.v 4)))) (.mul 4 (.v 8))) (.k 0)
private noncomputable def fy31:FQQ.RQ:=.le (.v 4) (.v 3)
private noncomputable def fy32:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 9)) (.v 10)) (.k 3)) (.mul 2 (.v 11))
private noncomputable def fy33:FQQ.RQ:=.le (.add (.add (.add (.v 12) (.sub (.v 7) (.mul 2 (.v 4)))) (.mul 4 (.sub (.add (.v 5) (.v 8)) (.add (.k 524288) (.dv (.sub (.v 3) (.v 4)) 2))))) (.k 2097176)) (.mul 9 (.v 11))
private noncomputable def fy34:FQQ.RQ:=.eq (.v 9) (.add (.v 7) (.mul 2 (.v 13)))
private noncomputable def fy35:FQQ.RQ:=.eq (.v 14) (.add (.sub (.add (.add (.mul 2 (.v 7)) (.mul 2 (.v 13))) (.v 6)) (.v 3)) (.mul 2 (.v 8)))
private noncomputable def fy36:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 6)) (.v 7)) (.k 1)) (.add (.v 12) (.v 15))
private noncomputable def fy37:FQQ.RQ:=.le (.v 12) (.v 11)
private noncomputable def fy38:FQQ.RQ:=.le (.add (.add (.v 5) (.v 10)) (.k 5)) (.mul 2 (.v 11))
private noncomputable def fy39:FQQ.RQ:=.le (.k 0) (.v 16)
private noncomputable def fy40:FQQ.RQ:=.le (.k 0) (.v 10)
private noncomputable def fy41:FQQ.RQ:=.le (.add (.v 15) (.k 2)) (.v 11)
private noncomputable def fy42:FQQ.RQ:=.le (.add (.add (.k 524288) (.dv (.sub (.v 3) (.v 4)) 2)) (.mul 2 (.sub (.v 7) (.mul 2 (.v 4))))) (.add (.add (.add (.add (.dv (.v 5) 2) (.sub (.add (.v 6) (.v 7)) (.v 4))) (.v 8)) (.mul 2 (.v 16))) (.mul 2 (.add (.v 2) (.v 18))))
private noncomputable def fy43:FQQ.RQ:=.le (.k 0) (.v 0)
private noncomputable def fy44:FQQ.RQ:=.le (.k 0) (.v 17)
private noncomputable def fy45:FQQ.RQ:=.le (.add (.mul 1000 (.v 11)) (.mul 1282 (.add (.mul 2 (.v 2)) (.v 18)))) (.add (.k 313368000) (.mul 1210 (.v 16)))
private noncomputable def fy46:FQQ.RQ:=.le (.add (.v 2) (.v 18)) (.k 19000)
private noncomputable def fy47:FQQ.RQ:=.le (.add (.add (.add (.mul 2 (.v 8)) (.mul 3 (.sub (.v 7) (.mul 2 (.v 4))))) (.mul 2 (.v 2))) (.mul 2 (.v 18))) (.k 134500)
private noncomputable def fy48:FQQ.RQ:=.le (.mul 4 (.v 19)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 3) (.v 4)) 2)) (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.mul 4 (.dv (.sub (.v 3) (.v 4)) 2))))) (.mul 8 (.k 0)))
private noncomputable def fy49:FQQ.RQ:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.v 2)) (.mul 305746660 (.v 18))) (.neg (.mul 288208737 (.v 16)))) (.mul 100000200 (.sub (.sub (.dv (.v 5) 2) (.mul 2 (.v 0))) (.add (.mul 2 (.v 1)) (.v 17))))) (.mul 133320828 (.sub (.sub (.sub (.sub (.add (.v 6) (.v 7)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 1)) (.v 17))) (.v 1)))) (.neg (.mul 72425712 (.sub (.v 7) (.mul 2 (.v 4)))))) (.neg (.mul 49016583 (.sub (.add (.sub (.add (.k 524288) (.dv (.sub (.v 3) (.v 4)) 2)) (.v 8)) (.v 0)) (.v 1))))) (.mul 30890910 (.v 20))) (.mul 50 (.v 21))) (.mul 36212881 (.mul 2 (.v 1)))) (.neg (.mul 89702997 (.add (.k 524288) (.dv (.sub (.v 3) (.v 4)) 2))))) (.mul 17624393 (.dv (.sub (.v 3) (.v 4)) 2))) (.neg (.k 152873120))) (.mul 1716159 (.v 19)))
private noncomputable def fy50:FQQ.RQ:=.le (.mul 4 (.v 20)) (.add (.mul 4 (.dv (.sub (.v 3) (.v 4)) 2)) (.sub (.v 7) (.mul 2 (.v 4))))
private noncomputable def fy51:FQQ.RQ:=.le (.mul 4 (.v 22)) (.add (.mul 8 (.dv (.sub (.v 3) (.v 4)) 2)) (.sub (.v 7) (.mul 2 (.v 4))))
private noncomputable def fy52:FQQ.RQ:=.le (.v 21) (.sub (.v 7) (.mul 2 (.v 4)))
private noncomputable def fy53:FQQ.RQ:=.lt (.k 0) (.add (.sub (.sub (.sub (.sub (.k 340372128000) (.mul 1100000 (.v 11))) (.mul 20000 (.v 23))) (.mul 1433000 (.v 2))) (.mul 1403000 (.v 18))) (.mul 1346750 (.v 16)))
private noncomputable def fy54:FQQ.RQ:=.le (.k 0) (.v 23)
private noncomputable def fy55:FQQ.RQ:=.le (.k 0) (.add (.sub (.sub (.sub (.add (.sub (.sub (.add (.sub (.sub (.sub (.sub (.k 1379427970649856) (.mul 4398279200 (.v 12))) (.mul 80038240 (.v 23))) (.mul 3046649318 (.v 4))) (.mul 5673928600 (.v 19))) (.mul 5315231162 (.v 17))) (.mul 7225152160 (.v 1))) (.mul 1284435840 (.v 2))) (.mul 4478317440 (.v 18))) (.mul 6403059200 (.v 3))) (.mul 17925441118 (.v 24))) (.mul 12200000000 (.v 25))) (.mul 20840000000 (.v 26)))
private noncomputable def fy56:FQQ.RQ:=.le (.add (.mul 1000 (.v 12)) (.mul 1282 (.add (.mul 2 (.v 4)) (.v 19)))) (.add (.k 313368000) (.mul 1210 (.v 17)))
private noncomputable def fy57:FQQ.RQ:=.lt (.sub (.sub (.add (.add (.mul 1000000 (.v 12)) (.mul 2350477 (.v 4))) (.mul 1175133 (.v 19))) (.mul 1103560 (.v 17))) (.mul 85519 (.v 0))) (.k 286698000000)
private noncomputable def fy58:FQQ.RQ:=.le (.v 22) (.sub (.v 9) (.mul 2 (.v 6)))
private noncomputable def fy59:FQQ.RQ:=.le (.mul 4 (.v 21)) (.add (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.v 9) (.mul 2 (.v 6))))
private noncomputable def fy60:FQQ.RQ:=.le (.v 13) (.v 12)
private noncomputable def fy61:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 8)) (.v 9)) (.k 1)) (.add (.v 13) (.v 16))
private noncomputable def fy62:FQQ.RQ:=.eq (.v 15) (.add (.sub (.add (.add (.mul 2 (.v 9)) (.mul 2 (.v 14))) (.v 8)) (.v 5)) (.mul 2 (.v 10)))
private noncomputable def fy63:FQQ.RQ:=.le (.add (.add (.add (.v 13) (.sub (.v 9) (.mul 2 (.v 6)))) (.mul 4 (.sub (.add (.v 7) (.v 10)) (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2))))) (.k 2097176)) (.mul 9 (.v 12))
private noncomputable def fy64:FQQ.RQ:=.le (.k 0) (.v 2)
private noncomputable def fy65:FQQ.RQ:=.le (.k 0) (.v 27)
private noncomputable def fy66:FQQ.RQ:=.le (.add (.add (.add (.v 16) (.mul 2 (.v 3))) (.v 27)) (.k 2)) (.v 12)
private noncomputable def fy67:FQQ.RQ:=.le (.add (.add (.add (.v 7) (.mul 4 (.v 3))) (.v 27)) (.k 5)) (.mul 2 (.v 12))
private noncomputable def fy68:FQQ.RQ:=.le (.k 0) (.v 3)
private noncomputable def fy69:FQQ.RQ:=.le (.add (.add (.add (.v 7) (.v 11)) (.mul 3 (.v 3))) (.k 5)) (.mul 2 (.v 12))
private noncomputable def fy70:FQQ.RQ:=.le (.add (.add (.v 7) (.mul 5 (.v 3))) (.k 5)) (.mul 2 (.v 12))
private noncomputable def fy71:FQQ.RQ:=.le (.add (.add (.add (.k 52) (.mul 8 (.v 15))) (.mul 16 (.v 8))) (.mul 28 (.v 3))) (.add (.add (.add (.mul 17 (.v 12)) (.mul 7 (.v 13))) (.mul 4 (.v 11))) (.mul 16 (.v 14)))
private noncomputable def fy72:FQQ.RQ:=.le (.add (.v 12) (.mul 3 (.add (.v 4) (.v 19)))) (.k 342400)
private noncomputable def fy73:FQQ.RQ:=.le (.add (.add (.add (.mul 2 (.v 10)) (.mul 3 (.sub (.v 9) (.mul 2 (.v 6))))) (.mul 2 (.v 4))) (.mul 2 (.v 19))) (.k 134500)
private noncomputable def fy74:FQQ.RQ:=.le (.mul 4 (.v 20)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.sub (.v 9) (.mul 2 (.v 6))) (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 8 (.k 0)))
private noncomputable def fy75:FQQ.RQ:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.v 4)) (.mul 305746660 (.v 19))) (.neg (.mul 288208737 (.v 17)))) (.mul 100000200 (.sub (.sub (.dv (.v 7) 2) (.mul 2 (.v 1))) (.add (.mul 2 (.v 2)) (.v 18))))) (.mul 133320828 (.sub (.sub (.sub (.sub (.add (.v 8) (.v 9)) (.v 6)) (.v 1)) (.add (.mul 2 (.v 2)) (.v 18))) (.v 2)))) (.neg (.mul 72425712 (.sub (.v 9) (.mul 2 (.v 6)))))) (.neg (.mul 49016583 (.sub (.add (.sub (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2)) (.v 10)) (.v 1)) (.v 2))))) (.mul 30890910 (.v 21))) (.mul 50 (.v 22))) (.mul 36212881 (.mul 2 (.v 2)))) (.neg (.mul 89702997 (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 17624393 (.dv (.sub (.v 5) (.v 6)) 2))) (.neg (.k 152873120))) (.mul 1716159 (.v 20)))
private noncomputable def fy76:FQQ.RQ:=.le (.k 0) (.v 24)
private noncomputable def fy77:FQQ.RQ:=.le (.v 25) (.v 4)
private noncomputable def fy78:FQQ.RQ:=.le (.k 0) (.v 26)
private noncomputable def fy79:FQQ.RQ:=.le (.v 26) (.v 1)
private noncomputable def fy80:FQQ.RQ:=.le (.add (.sub (.sub (.sub (.sub (.sub (.sub (.sub (.add (.add (.add (.add (.neg (.k 339572128000)) (.mul 1100000 (.v 12))) (.mul 20000 (.v 23))) (.mul 3863250 (.v 4))) (.mul 1413000 (.v 19))) (.mul 1336750 (.v 17))) (.mul 8000000 (.v 1))) (.mul 9680000 (.v 2))) (.mul 1120000 (.v 18))) (.mul 8400000 (.v 3))) (.mul 5519750 (.v 24))) (.mul 8100000 (.v 25))) (.mul 12000000 (.v 26))) (.k 0)
private noncomputable def fy81:FQQ.RQ:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 649183233 (.v 4)) (.mul 649183153 (.v 19))) (.neg (.mul 370624376 (.v 17)))) (.mul 100000200 (.sub (.sub (.dv (.v 7) 2) (.mul 2 (.v 1))) (.add (.mul 2 (.v 2)) (.v 18))))) (.mul 340266722 (.sub (.sub (.sub (.sub (.add (.v 8) (.v 9)) (.v 6)) (.v 1)) (.add (.mul 2 (.v 2)) (.v 18))) (.v 2)))) (.neg (.mul 208280097 (.sub (.v 9) (.mul 2 (.v 6)))))) (.neg (.mul 38638251 (.sub (.add (.sub (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2)) (.v 10)) (.v 1)) (.v 2))))) (.mul 69319125 (.sub (.v 13) (.v 0)))) (.mul 81948844 (.v 21))) (.mul 50 (.v 22))) (.mul 38187220 (.v 23))) (.neg (.mul 34498177 (.mul 2 (.v 2))))) (.neg (.mul 234979369 (.add (.k 524288) (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 20 (.dv (.sub (.v 5) (.v 6)) 2))) (.neg (.k 393592384))) (.mul 4552711 (.v 20)))
private noncomputable def fy82:FQQ.RQ:=.lt (.k 0) (.sub (.add (.sub (.sub (.sub (.add (.add (.add (.sub (.add (.neg (.k 1721884029350144)) (.mul 3601720800 (.v 12))) (.mul 80038240 (.v 24))) (.mul 8753350682 (.v 3))) (.mul 34526071400 (.v 19))) (.mul 12915231162 (.v 17))) (.mul 7225152160 (.v 0))) (.mul 6883288640 (.v 1))) (.mul 3521682560 (.v 18))) (.mul 8003824000 (.v 2))) (.mul 10525441118 (.v 25)))
private noncomputable def fy83:FQQ.RQ:=.le (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 4) (.v 5)) 2)) (.mul 2 (.v 6))) (.mul 4 (.sub (.add (.v 7) (.v 8)) (.v 5)))) (.mul 4 (.v 9))) (.k 0)
private noncomputable def fy84:FQQ.RQ:=.le (.v 5) (.v 4)
private noncomputable def fy85:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 10)) (.v 11)) (.k 3)) (.mul 2 (.v 12))
private noncomputable def fy86:FQQ.RQ:=.le (.add (.add (.add (.v 13) (.sub (.v 8) (.mul 2 (.v 5)))) (.mul 4 (.sub (.add (.v 6) (.v 9)) (.add (.k 524288) (.dv (.sub (.v 4) (.v 5)) 2))))) (.k 2097176)) (.mul 9 (.v 12))
private noncomputable def fy87:FQQ.RQ:=.eq (.v 10) (.add (.v 8) (.mul 2 (.v 14)))
private noncomputable def fy88:FQQ.RQ:=.eq (.v 15) (.add (.sub (.add (.add (.mul 2 (.v 8)) (.mul 2 (.v 14))) (.v 7)) (.v 4)) (.mul 2 (.v 9)))
private noncomputable def fy89:FQQ.RQ:=.le (.add (.add (.mul 2 (.v 7)) (.v 8)) (.k 1)) (.add (.v 13) (.v 16))
private noncomputable def fy90:FQQ.RQ:=.le (.add (.add (.v 6) (.v 11)) (.k 5)) (.mul 2 (.v 12))
private noncomputable def fy91:FQQ.RQ:=.le (.k 0) (.v 11)
private noncomputable def fy92:FQQ.RQ:=.le (.add (.v 16) (.k 2)) (.v 12)
private noncomputable def fy93:FQQ.RQ:=.le (.add (.add (.add (.v 6) (.v 11)) (.mul 3 (.v 2))) (.k 5)) (.mul 2 (.v 12))
private noncomputable def fy94:FQQ.RQ:=.le (.add (.add (.add (.k 52) (.mul 8 (.v 15))) (.mul 16 (.v 7))) (.mul 28 (.v 2))) (.add (.add (.add (.mul 17 (.v 12)) (.mul 7 (.v 13))) (.mul 4 (.v 11))) (.mul 16 (.v 14)))
private noncomputable def fy95:FQQ.RQ:=.le (.add (.mul 4 (.dv (.sub (.v 4) (.v 5)) 2)) (.k 32)) (.sub (.v 8) (.mul 2 (.v 5)))
private noncomputable def fy96:FQQ.RQ:=.le (.add (.v 3) (.v 19)) (.k 19000)
private noncomputable def fy97:FQQ.RQ:=.le (.add (.v 12) (.mul 3 (.add (.v 3) (.v 19)))) (.k 342400)
private noncomputable def fy98:FQQ.RQ:=.le (.add (.add (.add (.mul 2 (.v 9)) (.mul 3 (.sub (.v 8) (.mul 2 (.v 5))))) (.mul 2 (.v 3))) (.mul 2 (.v 19))) (.k 134500)
private noncomputable def fy99:FQQ.RQ:=.le (.k 0) (.v 25)
private noncomputable def fy100:FQQ.RQ:=.le (.mul 4 (.v 20)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 4) (.v 5)) 2)) (.sub (.sub (.v 8) (.mul 2 (.v 5))) (.mul 4 (.dv (.sub (.v 4) (.v 5)) 2))))) (.mul 8 (.k 0)))
private noncomputable def fy101:FQQ.RQ:=.le (.k 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 337723762 (.v 3)) (.mul 305746660 (.v 19))) (.neg (.mul 288208737 (.v 17)))) (.mul 100000200 (.sub (.sub (.dv (.v 6) 2) (.mul 2 (.v 0))) (.add (.mul 2 (.v 1)) (.v 18))))) (.mul 133320828 (.sub (.sub (.sub (.sub (.add (.v 7) (.v 8)) (.v 5)) (.v 0)) (.add (.mul 2 (.v 1)) (.v 18))) (.v 1)))) (.neg (.mul 72425712 (.sub (.v 8) (.mul 2 (.v 5)))))) (.neg (.mul 49016583 (.sub (.add (.sub (.add (.k 524288) (.dv (.sub (.v 4) (.v 5)) 2)) (.v 9)) (.v 0)) (.v 1))))) (.mul 30890910 (.v 21))) (.mul 50 (.v 22))) (.mul 36212881 (.mul 2 (.v 1)))) (.neg (.mul 89702997 (.add (.k 524288) (.dv (.sub (.v 4) (.v 5)) 2))))) (.mul 17624393 (.dv (.sub (.v 4) (.v 5)) 2))) (.neg (.k 152873120))) (.mul 1716159 (.v 20)))
private noncomputable def fy102:FQQ.RQ:=.le (.mul 4 (.v 21)) (.add (.mul 4 (.dv (.sub (.v 4) (.v 5)) 2)) (.sub (.v 8) (.mul 2 (.v 5))))
private noncomputable def fy103:FQQ.RQ:=.le (.mul 4 (.v 23)) (.add (.mul 8 (.dv (.sub (.v 4) (.v 5)) 2)) (.sub (.v 8) (.mul 2 (.v 5))))
private noncomputable def fy104:FQQ.RQ:=.le (.v 22) (.sub (.v 8) (.mul 2 (.v 5)))
private noncomputable def fy105:FQQ.RQ:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.mul 2 (.v 7))) (.mul 4 (.sub (.add (.v 8) (.v 9)) (.v 6)))) (.mul 4 (.v 10)))
private noncomputable def fy106:FQQ.RQ:=.le (.mul 4 (.v 21)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.sub (.v 9) (.mul 2 (.v 6))) (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 8 (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.mul 2 (.v 7))) (.mul 4 (.sub (.add (.v 8) (.v 9)) (.v 6)))) (.mul 4 (.v 10)))))
private noncomputable def fy107:FQQ.RQ:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 3) (.v 4)) 2)) (.mul 2 (.v 5))) (.mul 4 (.sub (.add (.v 6) (.v 7)) (.v 4)))) (.mul 4 (.v 8)))
private noncomputable def fy108:FQQ.RQ:=.le (.add (.mul 4 (.dv (.sub (.v 3) (.v 4)) 2)) (.k 32)) (.sub (.v 7) (.mul 2 (.v 4)))
private noncomputable def fy109:FQQ.RQ:=.le (.mul 4 (.v 19)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 3) (.v 4)) 2)) (.sub (.sub (.v 7) (.mul 2 (.v 4))) (.mul 4 (.dv (.sub (.v 3) (.v 4)) 2))))) (.mul 8 (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 3) (.v 4)) 2)) (.mul 2 (.v 5))) (.mul 4 (.sub (.add (.v 6) (.v 7)) (.v 4)))) (.mul 4 (.v 8)))))
private noncomputable def fy110:FQQ.RQ:=.le (.mul 4 (.v 20)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.sub (.sub (.v 9) (.mul 2 (.v 6))) (.mul 4 (.dv (.sub (.v 5) (.v 6)) 2))))) (.mul 8 (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 5) (.v 6)) 2)) (.mul 2 (.v 7))) (.mul 4 (.sub (.add (.v 8) (.v 9)) (.v 6)))) (.mul 4 (.v 10)))))
private noncomputable def fy111:FQQ.RQ:=.le (.k 0) (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 4) (.v 5)) 2)) (.mul 2 (.v 6))) (.mul 4 (.sub (.add (.v 7) (.v 8)) (.v 5)))) (.mul 4 (.v 9)))
private noncomputable def fy112:FQQ.RQ:=.le (.mul 4 (.v 20)) (.add (.mul 24 (.add (.mul 8 (.dv (.sub (.v 4) (.v 5)) 2)) (.sub (.sub (.v 8) (.mul 2 (.v 5))) (.mul 4 (.dv (.sub (.v 4) (.v 5)) 2))))) (.mul 8 (.sub (.sub (.add (.mul 8 (.dv (.sub (.v 4) (.v 5)) 2)) (.mul 2 (.v 6))) (.mul 4 (.sub (.add (.v 7) (.v 8)) (.v 5)))) (.mul 4 (.v 9)))))
@[reducible] private noncomputable def fyc0:List FQQ.CQ:=[⟨[fy0,fy1,fy2,fy3,fy4,fy5,fy6,fy7,fy8,fy9,fy10,fy11,fy12,fy13,fy14,fy15,fy16,fy17,fy18,fy19,fy20,fy21,fy22,fy23,fy24,fy25,fy26,fy27,fy28],[19316694693310448,636307882549238,15165017740181400,0,0,0,(-20935847154317552),28037164050179024,64979185904170082,0,35490403311827520,5672483003429200,0,36580865758694880,199143137206036800,18623155593963200,10467923577158776,28037164050179024,29662710244204272,2616980894289694,217766292800,2523061193489812,0,2527593500476800,91548029911275,53344725,3295734197899500,0,42675780000]⟩,⟨[fy0,fy105,fy2,fy3,fy4,fy5,fy6,fy7,fy8,fy9,fy10,fy11,fy12,fy13,fy14,fy15,fy16,fy17,fy18,fy19,fy20,fy21,fy22,fy23,fy106,fy25,fy26,fy27,fy28],[71747723146581664,6402469799091112,56327208749245200,0,5233961788579388,0,0,163954744055857952,222658541256276776,0,131821498015359360,21069222584165600,0,135871787103723840,739674509622422400,69171720777577600,0,163954744055857952,164010816446718144,0,808846230400,23577837859106212,0,9388204430342400,170017769835225,198137550,12241298449341000,0,158510040000]⟩]
private theorem fyk0:FQQ.allOkQ 25 340282366920938463463374607431768211456 fyc0=true:=by decide +kernel
@[reducible] private noncomputable def fyc1:List FQQ.CQ:=[⟨[fy29,fy30,fy31,fy32,fy33,fy34,fy35,fy36,fy37,fy38,fy39,fy40,fy41,fy42,fy43,fy13,fy44,fy45,fy46,fy47,fy48,fy49,fy50,fy51,fy52],[534280911792,0,108200,0,12254088200,0,0,133320828000,108812651600,1967494400,11780586240,1967494400,133320828000,0,764675622000,957041078000,466642056000,466642056,13257743808,230200,214519875,125,7722727500,0,100000]⟩,⟨[fy29,fy107,fy31,fy32,fy33,fy34,fy35,fy36,fy37,fy38,fy39,fy40,fy41,fy43,fy13,fy44,fy45,fy108,fy46,fy47,fy109,fy49,fy50,fy51,fy52],[1068561823584,14329104448,79546679248,0,0,0,0,181866694208,181866694208,284775361792,23561172480,284775361792,181866694208,1529351244000,1914082156000,933284112000,933284112,37765920208,0,13258204208,214519875,250,15445455000,0,200000]⟩]
private theorem fyk1:FQQ.allOkQ 23 18446744073709551616 fyc1=true:=by decide +kernel
@[reducible] private noncomputable def fyc2:List FQQ.CQ:=[⟨[fy53,fy30,fy31,fy32,fy33,fy34,fy35,fy36,fy37,fy38,fy39,fy40,fy41,fy54,fy43,fy13,fy44,fy45,fy46,fy47,fy48,fy49,fy50,fy51,fy52],[868206481662,424302464200000,2036894501825000,0,27823217338525000,0,0,300712495915900000,245066061238850000,0,12747541247551500,0,300712495915900000,17364129633240000,1715033601912150000,2146475655765350000,1046596469248200000,91569339420000,35307001981424000,339958269675000,481130538646875,280353125,17320726305187500,0,224282500000]⟩,⟨[fy53,fy107,fy31,fy32,fy33,fy34,fy35,fy36,fy37,fy38,fy39,fy40,fy41,fy54,fy43,fy13,fy44,fy45,fy108,fy46,fy47,fy109,fy49,fy50,fy51,fy52],[2146874273808204,40274269475509756000,207628630314335306000,0,0,0,0,502156334309800376000,502156334309800376000,791839438784531824000,31521727764906963000,791839438784531824000,502156334309800376000,42937485476164080000,4240882320543690300000,5307738956171764700000,2587991546188664400000,226429844999640000,102565705779692826000,19775448042407056000,34605948392981126000,594862395974709375,693248581250,42830159062042875000,0,554598865000000]⟩]
private theorem fyk2:FQQ.allOkQ 24 340282366920938463463374607431768211456 fyc2=true:=by decide +kernel
@[reducible] private noncomputable def fyc3:List FQQ.CQ:=[⟨[fy55,fy56,fy57,fy58,fy59,fy60,fy2,fy61,fy62,fy63,fy13,fy64,fy11,fy65,fy66,fy67,fy68,fy69,fy70,fy71,fy72,fy73,fy74,fy21,fy75,fy1,fy76,fy77,fy78,fy79,fy80,fy81],[2812162031723426817252171906175,3883008214254948097444726018607164800,7564814240899052926774985900400000,6245683983838830489145309565680000,541900771324703690619803055477149674800,8232342792133345242935962369291336028650,930639574393256657450564146241016327200,6159116694298034355759124439436391342200,(-2088909333983746115548860813789921351600),200752459233956535586642650713772048100,17388116726288819778634268132358699120800,7042676645363881555461970302311297870400,11129252261520678416266558578684098307200,9754338828641307180097840683130385641600,6159116694298034355759124439436391342200,3595222134343272824338716243693994299400,0,1044454666991873057774430406894960675800,0,261113666747968264443607601723740168950,684755437345722344999931335313346899200,121072717175654170400819895001726632800,15052778449327870530468290510750558100,151337201228306424319872376528850956400,7223810552514359586344882382500,0,14169386372065935238504462005728518114400,18872085043514989406575920997992532300000,20180412637462743020394245998761196000000,0,6565489114881579824327459043620683,583294427284178525086754574600]⟩,⟨[fy55,fy56,fy57,fy58,fy59,fy60,fy2,fy61,fy62,fy63,fy13,fy64,fy11,fy65,fy66,fy67,fy68,fy69,fy70,fy71,fy72,fy73,fy110,fy21,fy75,fy105,fy76,fy77,fy78,fy79,fy80,fy81],[26107610715413776370172864341625,36092742345116928433869230630542608000,70234370984490113481872380650000000,57995835142497988717241912032400000,5031869679125037081844351705950797010000,73062991787968742349999762897276444452000,8648153910514292512956859148939730892000,74679539803799824261860709014299664800000,0,3811460594026845963358595118915285174000,161445954105934760660546334027003179388000,65410916585752566164478027631511453272000,103368583157779312522479017838580730544000,74679539803799824261860709014299664800000,74679539803799824261860709014299664800000,0,0,0,39110992480883731201618772341551968080000,0,6356694543598328409076811532577784544000,1125376617725329592834554966130513924000,69886982517872982082736364738410319750,4308367963864095596459654288421813442000,67079285246154657740491342565500,665298084160620872169483022533415936000,131494243826453852285923295225612487780000,175281103301270171583570254940479745300000,187463991252729853482159284762467956000000,0,60962216546829412753046814803494413,5415508681967828156061047475000]⟩]
private theorem fyk3:FQQ.allOkQ 28 6277101735386680763835789423207666416102355444464034512896 fyc3=true:=by decide +kernel
@[reducible] private noncomputable def fyc4:List FQQ.CQ:=[⟨[fy82,fy83,fy84,fy85,fy86,fy87,fy88,fy89,fy60,fy90,fy68,fy91,fy92,fy76,fy43,fy13,fy11,fy93,fy94,fy95,fy96,fy97,fy98,fy99,fy100,fy101,fy102,fy103,fy104],[111164799809112,36407065839454577856432,364916501559505716109304,0,0,0,(-206896989723494845330944),167353311045394592486880,348388177053452582151456,48247151983369394122240,2705724599673774407785392,0,167353311045394592486880,8897434926673660442880,2707808034378791713305552,3148941528081671531079248,1553781717758409625784256,55201342878378028543232,25862123715436855666368,39617149172835489553144,551491158569903332736048,1562679152685083286227136,60819945383382728266632,1170058554785065995867216,534318081750501137313,311345325083807,19235480832169248988740,0,249076260067045600]⟩,⟨[fy82,fy111,fy84,fy85,fy86,fy87,fy88,fy89,fy60,fy90,fy68,fy91,fy92,fy76,fy43,fy13,fy11,fy93,fy94,fy95,fy96,fy97,fy98,fy99,fy112,fy101,fy102,fy103,fy104],[74105767570704,0,243383563975271781829328,0,0,0,(-18027355885778089363968),171530766046767311338560,187304702446823139532032,12160373392539742455040,1803716631866100731794464,179824620589850384213760,171530766046767311338560,5931295210208223720960,1805105511513829789481184,2099178241443926219880416,1035797186065509592282752,176677925140199686440704,2253419485722261170496,56403949375236475259728,367600653367775001118496,1041728481275717816003712,40564279614258523040304,779995893069638853807072,178096176321191158323,207552069850394,12822944620124469037080,0,166041655880315200]⟩]
private theorem fyk4:FQQ.allOkQ 26 340282366920938463463374607431768211456 fyc4=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

section EarlierProof
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem payFreshF69:Rules53 .f 16 ⟨649183233,649183153,-370624376,100000200,340266722,-208280097,-38638251,69319125,81948844,50,38187220,-34498177,-234979369,20,24599524,0,4552711⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 0 ⟨ζ,h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,yn,ezr,t0,l0,y0,trivial⟩
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,av,ur,yn,erz,t0,y0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,re,ut,ay,ezr,t0,y0,d0x0,d1x1,trivial⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 3 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ay,erz,t0,y0,d1x0,d1x2,d1x3,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,t0,y0,d1x0,d1x3,d2x0,trivial⟩
    ·rcases step53 b (0) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 5 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.cz,h.limit,h.pay.pole.1,ut,yn,ezr,t0,y0,d0x0,d1x3,d2x0,d3x0,trivial⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.limit,h.pay.pos,ut,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ezr,t0,y0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.oddLimit,ut,ezr,t0,y0,d1x3,d2x0,d3x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,t0,y0,d1x0,d1x2,d1x3,trivial⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.cz,re,ut,ay,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
         ·rcases step53 k (3) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,t0,y0,d1x0,d1x3,d3x0,d4x0,d5x0,d7x0,trivial⟩
          ·rcases step53 w (0) with d8x0|d8x0
           ·rcases step53 k (4) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pos,ut,yn,ez,y0,d1x0,d3x0,d5x0,d6x0,d8x0,d9x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d9x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d3x0,d4x0,d5x0,d7x0,d8x0,trivial⟩
        ·rcases step53 k (3) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,t0,y0,d1x0,d1x3,d3x0,d4x0,d6x0,trivial⟩
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases step53 k (4) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,yn,ezr,y0,d5x0,d7x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ezr,y0,d1x0,d1x3,d4x0,d6x0,d7x0,trivial⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·rcases step53 k (4) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,ut,ezr,t0,y0,d4x0,d5x0,d6x0,trivial⟩
         ·rcases step53 r (0) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (1) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 21 ⟨ζ,d2x0,d6x0,d7x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 22 ⟨ζ,h.q.he.1,h.q.hv.1,h.q.hv.2,h.q.hr,ya,d0x0,d4x0,d5x0,d8x0,trivial⟩
          ·rcases step53 e (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 23 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,ut,y0,d0x0,d1x0,d1x3,d3x0,d4x0,d5x0,d6x0,d7x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 24 ⟨ζ,h.q.hv.1,ya,ez,d0x0,d4x0,d5x0,d6x0,d8x0,trivial⟩
        ·rcases splitGap53 h.q.hp (by decide) (0) with d6x0|d6x0
         ·rcases step53 k (3) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 25 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,ut,erz,y0,d1x0,d4x0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.bi,h.cz,h.limit,ut,ez,erz,y0,d1x0,d1x3,d4x0,d5x0,d6x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.limit,h.pay.pos,ut,ay,hz.hw,y0,d1x0,d1x3,d3x0,d6x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 28 ⟨ζ,h.q.he.1,h.q.hv.2,t0,d0x0,d1x2,d3x0,vr,vw,trivial⟩
     ·rcases step53 a (0) with d3x0|d3x0
      ·rcases step53 k (5) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,yn,ezr,t0,y0,d1x0,d1x3,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,un,av,yn,y0,d0x0,d1x3,d3x0,d4x0,trivial⟩
      ·rcases step53 b (0) with d4x0|d4x0
       ·rcases step53 i (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk0 31 ⟨ζ,h.q.he.1,h.q.hr,t0,d0x0,d2x0,d3x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 0 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,y0,d0x0,d1x0,d1x3,d2x0,d4x0,d5x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ezr,y0,d0x0,d1x3,d2x0,d4x0,trivial⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases step53 a (1) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,yn,ezr,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 3 ⟨ζ,ay,d3x0,d5x0,trivial⟩
        ·rcases step53 k (4) with d6x0|d6x0
         ·rcases step53 r (0) with d7x0|d7x0
          ·rcases step53 k (3) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 4 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,re,ut,hz.hw,y0,d1x0,d4x0,d5x0,d7x0,d8x0,trivial⟩
           ·rcases step53 w (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 5 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,re,ut,y0,d1x0,d4x0,d5x0,d6x0,d7x0,d9x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,re,ut,ar,y0,d1x0,d1x3,d5x0,d7x0,d8x0,d9x0,trivial⟩
          ·rcases splitGap53 h.q.hp (by decide) (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 7 ⟨ζ,h.q.hv.1,ez,erz,t0,d6x0,d7x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,ut,ay,t0,y0,d1x0,d1x3,d4x0,d6x0,d8x0,trivial⟩
         ·rcases step53 a (2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 9 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,ez,y0,d1x0,d1x3,d2x0,d4x0,d5x0,d6x0,d7x0,trivial⟩
          ·rcases step53 b (0) with d8x0|d8x0
           ·rcases step53 i (0) with d9x0|d9x0
            ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 10 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.limit,h.pay.pos,ut,ay,erz,y0,d0x0,d1x0,d1x3,d4x0,d6x0,d8x0,d9x0,trivial⟩
            ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 11 ⟨ζ,h.q.hc,h.q.hL,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d4x0,d5x0,d6x0,d7x0,d8x0,d9x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 12 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d4x0,d5x0,d6x0,d7x0,d8x0,trivial⟩
       ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d4x0
        exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 13 ⟨ζ,d3x0,d4x1,trivial⟩
     ·rcases step53 b (0) with d3x0|d3x0
      ·rcases step53 i (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 14 ⟨ζ,h.q.he.1,h.q.hr,h.q.ha,t0,d0x0,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,y0,d0x0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,ut,ay,ezr,y0,d0x0,d1x3,d2x0,d3x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.q.ha,h.bi,h.cz,h.pay.pos,av,ur,yn,erz,t0,y0,d0x1,trivial⟩
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,av,yn,ezr,erz,az,t0,y0,d0x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,h.limit,re,ut,ay,ez,t0,y0,d0x0,d1x0,d1x1,trivial⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.q.hr,h.bi,h.cz,ut,ay,erz,t0,y0,d1x0,d1x2,d1x3,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 21 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,erz,hz.hw,t0,y0,d1x0,d1x3,d2x0,trivial⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,t0,y0,d0x0,d1x0,d1x3,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 23 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.bi,h.cz,h.limit,h.pay.pos,h.pay.pole.1,h.oddLimit,ut,ezr,t0,y0,d0x0,d1x3,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,ut,ay,ez,erz,t0,y0,d1x0,d1x2,d1x3,trivial⟩
    ·rcases step53 k (3) with d2x0|d2x0
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 25 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,t0,y0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,erz,t0,y0,d1x0,d2x0,d3x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·rcases h.neg hz with d4x0|⟨d4x0,d4x1⟩
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 27 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.cz,ut,yn,ay,erz,t0,y0,d0x0,d1x0,d1x3,d2x0,d5x0,d6x0,trivial⟩
         ·rcases step53 w (0) with d7x0|d7x0
          ·rcases step53 k (4) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 28 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.cz,h.pay.pos,h.pay.pole.1,re,ut,yn,ezr,y0,d5x0,d6x0,d7x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d3x0,d4x0,d5x0,d6x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,ut,ay,ez,y0,d1x0,d1x3,d2x0,d3x0,d5x0,d6x0,d7x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·rcases step53 k (4) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,yn,ezr,y0,d5x0,d6x0,d7x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 0 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,y0,d1x0,d1x3,d3x0,d4x0,d7x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hr,h.bi,h.cz,ut,ay,ez,ezr,y0,d1x0,d1x3,d2x0,d3x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.q.hr,h.q.ha,h.bi,h.cz,ut,yn,ez,t0,y0,d0x0,d1x0,d4x0,trivial⟩
      ·rcases step53 a (2) with d4x0|d4x0
       ·rcases h.vCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4,d5x5⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 3 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.oddLimit,re,ut,ya,t0,y0,d0x0,d1x0,d3x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.bi,h.cz,re,ut,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
        ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d5x0
         exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 5 ⟨ζ,ya,d3x0,d5x1,trivial⟩
       ·rcases step53 b (0) with d5x0|d5x0
        ·rcases step53 i (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.cz,ut,ay,erz,t0,y0,d0x0,d1x0,d1x3,d2x0,d3x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
    ·rcases step53 b (0) with d2x0|d2x0
     ·rcases step53 i (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.cz,h.limit,ut,ay,ezr,erz,t0,y0,d0x0,d1x0,d1x3,d2x0,d3x0,trivial⟩
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ay,ez,t0,y0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
       ·rcases step53 k (3) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hr,h.cz,h.pay.pos,ut,ez,erz,y0,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.q.hr,h.cz,h.pay.pos,ut,ya,ez,y0,d0x0,d1x0,d2x0,d3x0,d4x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,d6x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hr,h.bi,h.cz,h.pay.pos,h.pay.pole.1,re,ut,ay,ezr,t0,y0,d1x3,d2x0,d3x0,trivial⟩
      ·rcases step53 k (3) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 15 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hv.1,h.bi,h.cz,h.pay.pos,h.oddLimit,ut,erz,t0,y0,d1x0,d3x0,d4x0,trivial⟩
       ·rcases step53 w (0) with d5x0|d5x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 16 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.pole.1,h.oddLimit,re,ut,ya,ezr,y0,d0x0,d2x0,d3x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 17 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.2,h.bi,h.cz,h.limit,h.pay.pos,ut,ez,y0,d1x0,d1x3,d2x0,d3x0,d4x0,d5x0,trivial⟩
  ·have tf:4*(k-r+w)≤ -16:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
    ·rcases splitGap53 h.q.hp (by decide) (1) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 18 ⟨ζ,h.q.hv.1,ez,kwz,tf,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,kwz,y0,d0x0,d1x0,d2x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 20 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,uk,ay,kwz,tf,y0,d0x0,d1x1,d1x2,trivial⟩
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,kz,kwz,tf,y0,d0x0,d0x5,ve,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 0 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,cm,hg,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 1 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,hg,z0x0,z0x1,d1x0,trivial⟩
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 2 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,cm,hg,z0x0,z0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 3 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,hg,z0x0,z0x1,d1x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 4 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,ut,uv,av,yn,ay,cm,gr,her,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 0 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,hg,hk,hs,hL,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 1 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,av,yn,ay,hg,hk,hs,hL,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 2 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,hg,hk,hs,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 3 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,av,yn,ay,hg,hk,hs,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 4 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,ut,av,yn,hg,hk,hs,wax0,wax1,wax3,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 5 ⟨ζ,h.q.hc,h.q.he.2,h.so,h.cz,h.pay.pos,ut,uv,av,ay,hg,ie,hk,hs,wax0,wax1,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,ut,uv,av,ay,ie,hk,hs,g0x0,wax1,wax3,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 6 ⟨ζ,h.q.hc,h.q.hi,h.q.hs,h.bi,h.cz,h.pay.pos,ut,uk,ue,yn,hk,hs,rv,g0x0,wax0,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 6 ⟨ζ,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pos,re,ut,av,yn,cm,hk,hs,lmu,g0x0,y,d0x0,trivial⟩
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 7 ⟨ζ,g0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 7 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ue,yn,ay,hk,hs,rv,lmu,g0x0,y,d0x0,d1x1,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 8 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,um,ut,av,ay,hk,hs,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 9 ⟨ζ,h.q.he.1,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,h.pay.pos,ut,ue,yn,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1,trivial⟩
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 10 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 11 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hk,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f18 fzk4 12 ⟨ζ,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,ut,av,ue,yn,ay,cm,hk,hs,rv,lmu,y,d0x0,d1x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 8 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 9 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 10 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,ut,av,yn,hg,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases step53 r (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,un,av,yn,hg,la,high.eq,wax0,wax1,d0x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax1,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,yn,hg,high.eq,wax0,wax1,d1x0,d2x0,d2x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax1,d1x1,d1x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 15 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.cz,h.pay.pos,h.pay.pole.1,ut,av,yn,hg,la,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases step53 r (11) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 16 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,d1x0,trivial⟩
     ·rcases step53 r (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 w (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 19 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d0x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 20 ⟨ζ,h.q.hv.1,h.q.hv.2,hg,ie,lm,d0x0,d3x2,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (5) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 21 ⟨ζ,h.q.he.2,d0x0,d3x0,trivial⟩
       ·rcases step53 w (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 23 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,h.pay.pole.1,ay,high.eq,g0x0,wax0,wax2,d2x0,d3x0,d4x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 24 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pos,um,ay,hg,high.eq,wax0,wax2,d2x1,d2x2,trivial⟩
     ·rcases step53 r (12) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 25 ⟨ζ,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 26 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pos,h.pay.pole.1,yn,high.eq,g0x0,wax0,wax2,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 27 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pos,av,yn,ay,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (4) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 28 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,d2x0,trivial⟩
      ·rcases step53 a (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 29 ⟨ζ,h.q.hc,h.q.hv.1,h.bi,h.cz,ut,yn,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d1x0,d1x3,d2x0,d3x0,trivial⟩
       ·rcases step53 b (0) with d4x0|d4x0
        ·rcases step53 i (0) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 30 ⟨ζ,h.q.hc,h.cz,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d1x3,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk3 31 ⟨ζ,h.q.hc,h.cz,h.pay.pos,ut,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d4x0,d5x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 0 ⟨ζ,h.q.hc,h.bi,h.cz,h.pay.pos,ut,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d4x0,trivial⟩
     ·rcases step53 b (0) with d2x0|d2x0
      ·rcases step53 i (0) with d3x0|d3x0
       ·rcases splitGap53 h.q.hp (by decide) (5) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 1 ⟨ζ,h.q.hc,h.q.he.2,h.cz,ut,yn,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x3,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 2 ⟨ζ,h.q.hc,h.q.hi,h.cz,h.pay.pos,ut,ay,high.eq,high.w5,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d2x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 3 ⟨ζ,h.q.he.2,d0x0,d1x1,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 4 ⟨ζ,h.q.he.2,h.bi,d0x0,d1x1,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 5 ⟨ζ,h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 6 ⟨ζ,h.q.hc,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x3,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 7 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
     ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 8 ⟨ζ,h.q.hc,h.q.hL,h.bi,h.cz,h.pay.pos,h.pay.floor,av,yn,ay,ie,lm,high.eq,g0x0,wax0,y7,d0x0,d1x1,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,yn,high.eq,high.w2,g0x0,wax0,y7,d1x0,d1x1,d1x2,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.bi,h.cz,h.pay.floor,ut,ay,high.eq,high.w5,g0x0,wax0,y7,d0x0,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,d1x0,d1x1,d1x3,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.q.hv.2,h.bi,h.cz,ut,ay,ie,lm,high.eq,g0x0,wax0,y7,d1x0,d1x1,d1x3,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,h.pay.floor,yn,high.eq,high.w2,g0x0,wax0,y7,d0x0,d0x1,d0x5,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.1,h.bi,h.cz,h.pay.floor,ut,av,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 15 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 16 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f17 fzk5 17 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pos,un,ut,av,yn,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩

theorem payF367:Rules53 .f 16 ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQC.f13 fzk6 0 ⟨ζ,h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,ezr,kwz,l0,y0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f13 fzk6 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hr,h.bi,h.cz,ut,ur,erz,hz.hw,t0,y0,trivial⟩
  ·have tf:4*(k-r+w)≤ -16:=by omega
   exact Int.not_lt.mp fun ζ=>FQC.f13 fzk6 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,ut,uk,ez,kz,kwz,tf,y0,trivial⟩
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases more (by omega) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 22 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,yn,ya,cm,hg,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 0 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,hg,z0x0,z0x1,d0x0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 1 ⟨ζ,h.q.hL,h.q.hi,h.q.hv.2,h.b0,h.so,h.cz,ut,uv,cm,ie,gr,her,z0x0,z0x1,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 23 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,hL,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 0 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,hL,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 24 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 1 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,hg,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 25 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,ut,av,hg,hs,wax0,wax1,wax3,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 2 ⟨ζ,h.q.hc,h.q.he.2,h.b0,h.so,h.cz,ut,uv,hg,ie,hk,wax0,wax1,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 2 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,ut,uv,ie,hk,g0x0,wax1,wax3,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 3 ⟨ζ,h.q.hc,h.q.hi,h.q.hr,h.b0,h.so,h.cz,un,ut,ue,hk,rv,g0x0,wax0,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk2 26 ⟨ζ,h.q.he.2,h.q.hi,h.q.hv.1,h.q.ha,h.b0,h.so,h.cz,un,ut,ue,cm,hs,lmu,g0x0,y,d0x0,trivial⟩
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 4 ⟨ζ,g0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 3 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,hk,rv,lmu,g0x0,y,d0x0,d1x1,trivial⟩
    ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
     ·rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 4 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,um,ut,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 5 ⟨ζ,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,ue,hk,y,d1x0,d1x1,d2x0,d3x0,d3x1,trivial⟩
     ·have vr:=hv d2x0
      rcases nearDiv53 nuq with d3x0|⟨d3x0,d3x1⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 6 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,d2x5,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 7 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hk,y,d1x0,d1x1,d2x0,d2x5,vr,d3x0,d3x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 8 ⟨ζ,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,un,ut,ue,cm,hk,rv,lmu,y,d0x0,d1x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 9 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 10 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 11 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,av,hg,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases step53 r (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 12 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,d0x0,trivial⟩
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,hg,la,high.eq,wax0,wax1,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 14 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax1,d1x1,d1x2,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 15 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,ut,av,hg,la,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (5) with d0x0|d0x0
    ·rcases step53 i (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 16 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.ha,h.b0,hg,la,high.eq,wax0,d0x0,d1x0,trivial⟩
     ·rcases step53 r (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 17 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d2x0,trivial⟩
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases step53 k (9) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 5 ⟨ζ,h.q.hv.1,h.q.hv.2,h.b0,h.so,wax0,d2x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 6 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hv.2,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 18 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d0x0,d3x2,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases step53 k (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 7 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,h.pay.pole.1,ie,g0x0,wax0,wax2,d0x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk7 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,g0x0,wax0,wax2,d0x0,d1x0,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.b0,h.so,h.cz,um,hg,high.eq,wax0,wax2,d2x1,d2x2,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax2,d0x0,d1x0,d1x1,d1x5,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 21 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,av,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
     ·rcases step53 k (13) with d2x0|d2x0
      ·rcases step53 r (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 22 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,hg,lm,high.eq,d1x1,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 23 ⟨ζ,h.q.hc,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,d1x2,d2x0,d3x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 24 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
     ·rcases step53 k (13) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 25 ⟨ζ,h.q.he.2,lm,high.eq,g0x0,wax0,d0x0,d1x1,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 26 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.q.ha,h.bi,h.cz,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 27 ⟨ζ,h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 28 ⟨ζ,h.q.hc,h.q.he.1,h.bi,h.cz,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,d1x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 29 ⟨ζ,h.q.hc,h.q.he.2,h.q.hi,h.bi,h.cz,h.pay.pole.1,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 30 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk8 31 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,un,ut,av,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f15 fzk9 0 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f15 fzk9 1 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f15 fzk9 2 ⟨ζ,h.q.hL,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,av,lm,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end EarlierProof

namespace ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
open B6430Wall1R B6430Wall1R.Point39 BetaKernel.Table
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option linter.unusedVariables false

theorem passF367 {x:ℕ→ℚ} {z back ee db dt du ix sl joint cr xr sr:ℚ}
 (gate:StableGuard63 x z) (fit:Fits60 x z) (b:Base53 x z ee db dt du ix sl back) (bound:du≤db) (ri:wall1RowI x) (le:lossE x)
 (band:Band53 16 ((x 18-x 19)/2) (x 15-2*x 19) joint cr xr)
 (fee:Fee53 .f ((x 18-x 19)/2) (x 15-2*x 19) (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) sr)
 (prices:∀ d:Line53,Eligible53 .f 16 d → 0≤d.total 16 db (2*dt+du) back dt (x 14) ((x 18-x 19)/2) (x 10) (x 17+x 15-x 19) (x 15-2*x 19) (x 4+x 5) (x 5) (x 6) (x 8-z) joint cr xr sr)
  (cap:joint≤x 15-2*x 19):Price60 (x 1) (x 4) (x 5) (x 6) db dt du ix back:=by
 unfold wall1RowI qDegree uDegree yDegree at ri
 unfold lossE at le
 have mn:=band.mn
 norm_num at mn
 simp only[Fee53] at fee
 have add69:=prices ⟨649183233,649183153,-370624376,100000200,340266722,-208280097,-38638251,69319125,81948844,50,38187220,-34498177,-234979369,20,24599524,0,4552711⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payFreshF69⟩
 norm_num[Line53.total,Line53.offset] at add69
 have row:=prices ⟨337723762,305746660,-288208737,100000200,133320828,-72425712,-49016583,0,30890910,50,0,36212881,-89702997,17624393,9554570,0,1716159⟩ ⟨by decide,by decide,by decide,by rw[ite_eq_right (by decide)];exact payF367⟩
 norm_num[Line53.total,Line53.offset] at row
 rcases le_total (8*((x 18-x 19)/2)+2*x 10-4*(x 17+x 15-x 19)-4*x 14) 0 with sig|sig
 ·rw[max_eq_left sig] at fee
  constructor
  ·exact _root_.not_lt.mp fun ζ=>FQQ.f25 fyk0 0 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap,trivial⟩
  ·exact _root_.not_lt.mp fun ζ=>FQQ.f23 fyk1 0 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.cor,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap,trivial⟩
  ·intro h0 h1 h2 h3
   exact _root_.not_lt.mp fun ζ=>FQQ.f24 fyk2 0 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,fit.low,fit.volume,fee,row,band.cc,band.xx,cap,trivial⟩
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;exact _root_.not_le.mp fun ζ=>FQQ.f28 fyk3 0 ⟨ζ,gate.short41b,gate.cross15,band.cap,band.cc,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,fit.range,fit.volume,fee,mn,row,sig,h0,h4,h5,h6,h7,add69,trivial⟩
   ·exact _root_.not_lt.mp fun ζ=>FQQ.f26 fyk4 0 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap,trivial⟩
 ·rw[max_eq_right sig] at fee
  constructor
  ·exact _root_.not_lt.mp fun ζ=>FQQ.f25 fyk0 1 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.n3,b.p8,b.dn,b.un,b.ht,b.r0,b.r3,b.r4,b.r6,gate.cross15,mn,fit.range,fit.volume,fee,row,band.cc,band.xx,cap,trivial⟩
  ·exact _root_.not_lt.mp fun ζ=>FQQ.f23 fyk1 1 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap,trivial⟩
  ·intro h0 h1 h2 h3
   exact _root_.not_lt.mp fun ζ=>FQQ.f24 fyk2 1 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n3,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,gate.short41b,mn,fit.low,fit.volume,fee,row,band.cc,band.xx,cap,trivial⟩
  ·intro j l g h0 h1 h2 h3 h4 h5 h6 h7
   refine ⟨?_,?_⟩
   ·left;exact _root_.not_le.mp fun ζ=>FQQ.f28 fyk3 1 ⟨ζ,gate.short41b,gate.cross15,band.cap,band.cc,b.p9,b.p14,b.p15,b.p16,b.p17,b.dn,b.tn,b.un,b.sn,b.hb,b.hm,b.ixn,b.r0,b.r4,b.r6,fit.range,fit.volume,fee,mn,row,sig,h0,h4,h5,h6,h7,add69,trivial⟩
   ·exact _root_.not_lt.mp fun ζ=>FQQ.f26 fyk4 1 ⟨ζ,sig,b.p14,b.p12,b.p17,b.p13,b.p16,b.p15,b.p9,b.p11,b.n0,b.p8,b.p10,b.bn,b.dn,b.tn,b.un,b.r0,b.r6,mn,fit.low,fit.range,fit.volume,h0,fee,row,band.cc,band.xx,cap,trivial⟩
end ProximityPrize.SubmissionBinaryLower.AlphaTerminalLog6430
