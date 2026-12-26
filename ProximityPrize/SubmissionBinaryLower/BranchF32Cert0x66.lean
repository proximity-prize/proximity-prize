import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32402856 (.sub (.v 0) (.v 1))) (.mul 16200099 (.v 1))) (.mul (-25212982) (.v 2))) (.mul 5805843 (.v 3))) (.mul 6801247 (.sub (.v 4) (.v 5)))) (.mul (-12606491) (.v 6))) (.mul (-2361413) (.sub (.v 7) (.v 5)))) (.mul 1178919 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 1786060 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 20 (.v 12))) (.mul 558406 (.v 13))) (.mul 99223 (.v 14))) (.k 0)
private noncomputable def fz1:FQC.R:=.le (.k 0) (.v 11)
private noncomputable def fz2:FQC.R:=.le (.k 0) (.v 0)
private noncomputable def fz3:FQC.R:=.le (.k 0) (.v 2)
private noncomputable def fz4:FQC.R:=.le (.v 1) (.v 0)
private noncomputable def fz5:FQC.R:=.le (.add (.sub (.mul 4 (.v 2)) (.mul 3 (.v 0))) (.v 1)) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fz6:FQC.R:=.le (.k 0) (.v 12)
private noncomputable def fz7:FQC.R:=.le (.k 0) (.v 5)
private noncomputable def fz8:FQC.R:=.le (.mul 2 (.v 5)) (.v 10)
private noncomputable def fz9:FQC.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def fz10:FQC.R:=.le (.add (.add (.v 6) (.mul 2 (.v 2))) (.mul 2 (.v 5))) (.v 4)
private noncomputable def fz11:FQC.R:=.le (.add (.v 6) (.mul 2 (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def fz12:FQC.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def fz13:FQC.R:=.le (.k 0) (.v 13)
private noncomputable def fz14:FQC.R:=.le (.k 0) (.v 14)
private noncomputable def fz15:FQC.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def fz16:FQC.R:=.le (.k 0) (.v 6)
private noncomputable def fz17:FQC.R:=.le (.k 32) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz18:FQC.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fz19:FQC.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def fz20:FQC.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def fz21:FQC.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def fz22:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 3))
private noncomputable def fz23:FQC.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def fz24:FQC.R:=.le (.mul 2 (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def fz25:FQC.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def fz26:FQC.R:=.le (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 32 (.neg (.k 2)))
private noncomputable def fz27:FQC.R:=.le (.v 6) (.k 1)
private noncomputable def fz28:FQC.R:=.le (.add (.v 2) (.mul 3 (.v 5))) (.v 8)
private noncomputable def fz29:FQC.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def fz30:FQC.R:=.le (.sub (.mul 2 (.v 7)) (.mul 2 (.v 0))) (.v 8)
private noncomputable def fz31:FQC.R:=.le (.mul 2 (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz32:FQC.R:=.le (.mul 32 (.add (.neg (.k 2)) (.k 1))) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz33:FQC.R:=.le (.v 2) (.k 0)
private noncomputable def fz34:FQC.R:=.le (.k 2) (.v 10)
private noncomputable def fz35:FQC.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def fz36:FQC.R:=.le (.k 0) (.v 10)
private noncomputable def fz37:FQC.R:=.le (.v 4) (.k 8)
private noncomputable def fz38:FQC.R:=.le (.v 3) (.sub (.v 8) (.mul 2 (.v 7)))
private noncomputable def fz39:FQC.R:=.le (.sub (.v 8) (.v 9)) (.mul 2 (.k 0))
private noncomputable def fz40:FQC.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def fz41:FQC.R:=.le (.mul 2 (.add (.k 0) (.k 1))) (.sub (.v 8) (.v 9))
private noncomputable def fz42:FQC.R:=.le (.v 7) (.k 0)
private noncomputable def fz43:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def fz44:FQC.R:=.le (.add (.sub (.v 8) (.mul 2 (.v 7))) (.k 1)) (.v 3)
private noncomputable def fz45:FQC.R:=.le (.add (.v 4) (.mul 2 (.v 7))) (.mul 2 (.v 8))
private noncomputable def fz46:FQC.R:=.le (.k 0) (.v 7)
private noncomputable def fz47:FQC.R:=.eq (.v 2) (.k 1)
private noncomputable def fz48:FQC.R:=.le (.k 4) (.sub (.mul 2 (.v 3)) (.v 7))
private noncomputable def fz49:FQC.R:=.le (.v 5) (.k 0)
private noncomputable def fz50:FQC.R:=.eq (.v 6) (.k 0)
private noncomputable def fz51:FQC.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def fz52:FQC.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def fz53:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 4))
private noncomputable def fz54:FQC.R:=.le (.mul 2 (.add (.k 4) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz55:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 32402856 (.sub (.v 0) (.v 1))) (.mul 16200099 (.v 1))) (.mul (-25212982) (.v 2))) (.mul 5805843 (.v 3))) (.mul 6801247 (.sub (.v 4) (.v 5)))) (.mul (-12606491) (.v 6))) (.mul (-2361413) (.sub (.v 7) (.v 5)))) (.mul 1178919 (.sub (.add (.sub (.v 8) (.v 9)) (.mul 2 (.v 10))) (.mul 2 (.v 5))))) (.mul 1786060 (.v 11))) (.mul 27570969 (.v 6))) (.mul 5000000000 (.v 10))) (.mul (-5210257) (.v 15))) (.mul 20 (.v 12))) (.mul 558406 (.v 13))) (.mul 99223 (.v 14))) (.k 0)
private noncomputable def fz56:FQC.R:=.le (.sub (.v 15) (.k 32)) (.v 11)
private noncomputable def fz57:FQC.R:=.le (.k 32) (.v 15)
private noncomputable def fz58:FQC.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def fz59:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 14)
private noncomputable def fz60:FQC.R:=.le (.sub (.mul 2 (.v 15)) (.v 0)) (.v 4)
private noncomputable def fz61:FQC.R:=.le (.add (.v 8) (.mul 2 (.v 15))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fz62:FQC.R:=.le (.sub (.add (.mul 2 (.v 15)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fz63:FQC.R:=.le (.k 0) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz64:FQC.R:=.le (.mul (-15) (.k 32)) (.v 14)
private noncomputable def fz65:FQC.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 4 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def fz66:FQC.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def fz67:FQC.R:=.le (.add (.mul 2 (.v 15)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fz68:FQC.R:=.le (.k 0) (.v 8)
private noncomputable def fz69:FQC.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def fz70:FQC.R:=.le (.v 16) (.k 32)
private noncomputable def fz71:FQC.R:=.le (.mul (-10) (.k 32)) (.v 14)
private noncomputable def fz72:FQC.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 15))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def fz73:FQC.R:=.le (.sub (.mul 4 (.v 15)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def fz74:FQC.R:=.le (.v 16) (.mul 2 (.k 32))
private noncomputable def fz75:FQC.R:=.le (.mul 2 (.k 32)) (.v 13)
private noncomputable def fz76:FQC.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def fz77:FQC.R:=.le (.v 16) (.mul 3 (.k 32))
private noncomputable def fz78:FQC.R:=.le (.mul 6 (.k 32)) (.v 14)
private noncomputable def fz79:FQC.R:=.le (.k 0) (.v 4)
private noncomputable def fz80:FQC.R:=.le (.sub (.sub (.mul 2 (.v 7)) (.v 4)) (.mul 6 (.v 0))) (.mul 4 (.v 3))
private noncomputable def fz81:FQC.R:=.le (.mul 2 (.v 2)) (.v 4)
private noncomputable def fz82:FQC.R:=.eq (.v 15) (.k 32)
private noncomputable def fz83:FQC.R:=.le (.mul 4 (.k 32)) (.v 13)
private noncomputable def fz84:FQC.R:=.le (.mul 30 (.k 32)) (.v 14)
private noncomputable def fz85:FQC.R:=.le (.mul 3 (.v 7)) (.sub (.add (.mul 2 (.v 4)) (.mul 3 (.v 0))) (.mul 4 (.v 2)))
private noncomputable def fz86:FQC.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def fz87:FQC.R:=.le (.mul 2 (.k 32)) (.v 15)
private noncomputable def fz88:FQC.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 16))) (.v 14)
private noncomputable def fz89:FQC.R:=.eq (.v 11) (.v 15)
private noncomputable def fz90:FQC.R:=.le (.k 0) (.v 1)
private noncomputable def fz91:FQC.R:=.eq (.v 15) (.mul 3 (.k 32))
private noncomputable def fz92:FQC.R:=.le (.mul 2 (.v 15)) (.mul 3 (.v 11))
private noncomputable def fz93:FQC.R:=.le (.v 16) (.sub (.mul 4 (.v 15)) (.k 32))
private noncomputable def fz94:FQC.R:=.le (.mul 4 (.v 15)) (.v 13)
private noncomputable def fz95:FQC.R:=.le (.mul 4 (.v 15)) (.v 16)
private noncomputable def fz96:FQC.R:=.le (.mul 4 (.k 32)) (.v 11)
private noncomputable def fz97:FQC.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def fz98:FQC.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def fz99:FQC.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 15)) (.v 8)) (.v 4))
private noncomputable def fz100:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 0 (.k 32))
private noncomputable def fz101:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 1 (.k 32))
private noncomputable def fz102:FQC.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul 2 (.v 3)) (.v 7)) (.mul 3 (.v 0))) (.mul 4 (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def fz103:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 2 (.k 32))
private noncomputable def fz104:FQC.R:=.le (.mul 0 (.k 32)) (.v 14)
private noncomputable def fz105:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 3 (.k 32))
private noncomputable def fz106:FQC.R:=.le (.mul (-13) (.k 32)) (.v 14)
private noncomputable def fz107:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 14))
private noncomputable def fz108:FQC.R:=.le (.mul 2 (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz109:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 4 (.k 32))
private noncomputable def fz110:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 5 (.k 32))
private noncomputable def fz111:FQC.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def fz112:FQC.R:=.le (.v 4) (.k 22)
private noncomputable def fz113:FQC.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def fz114:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 11))
private noncomputable def fz115:FQC.R:=.eq (.v 8) (.k 1)
private noncomputable def fz116:FQC.R:=.le (.mul 2 (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz117:FQC.R:=.le (.v 7) (.k 42)
private noncomputable def fz118:FQC.R:=.le (.v 3) (.k 21)
private noncomputable def fz119:FQC.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def fz120:FQC.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def fz121:FQC.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 15)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fz122:FQC.R:=.le (.v 7) (.sub (.add (.mul 2 (.v 4)) (.v 0)) (.mul 4 (.v 2)))
private noncomputable def fz123:FQC.R:=.eq (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul 6 (.k 32))
private noncomputable def fz124:FQC.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def fz125:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 10))
private noncomputable def fz126:FQC.R:=.le (.k 0) (.sub (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def fz127:FQC.R:=.le (.mul 2 (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz128:FQC.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 15)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fz129:FQC.R:=.le (.k 2) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fz130:FQC.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def fz131:FQC.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.k 1)
private noncomputable def fz132:FQC.R:=.le (.mul 7 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz133:FQC.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def fz134:FQC.R:=.le (.mul 8 (.k 32)) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def fz135:FQC.R:=.eq (.v 15) (.mul 2 (.k 32))
private noncomputable def fz136:FQC.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def fz137:FQC.R:=.le (.mul 4 (.k 32)) (.v 15)
private noncomputable def fz138:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 9))) (.mul 5000000000 (.v 8))) (.mul 20 (.v 10))) (.mul 395570 (.v 11))) (.mul 76939 (.v 13))) (.mul 103283 (.v 12))) (.k 0)
private noncomputable def fz139:FQC.R:=.le (.k 0) (.v 9)
private noncomputable def fz140:FQC.R:=.le (.mul 2 (.v 5)) (.v 8)
private noncomputable def fz141:FQC.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def fz142:FQC.R:=.le (.neg (.k 32)) (.v 11)
private noncomputable def fz143:FQC.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def fz144:FQC.R:=.le (.mul (-9) (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fz145:FQC.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 12)
private noncomputable def fz146:FQC.R:=.le (.k 2) (.v 8)
private noncomputable def fz147:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 11))) (.mul 5000000000 (.v 10))) (.mul 20 (.v 12))) (.mul 395570 (.v 13))) (.mul 76939 (.v 15))) (.mul 103283 (.v 14))) (.k 0)
private noncomputable def fz148:FQC.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def fz149:FQC.R:=.le (.v 3) (.k 0)
private noncomputable def fz150:FQC.R:=.le (.v 0) (.k 0)
private noncomputable def fz151:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 0)
private noncomputable def fz152:FQC.R:=.le (.add (.k 0) (.k 1)) (.v 3)
private noncomputable def fz153:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 10))) (.mul 5000000000 (.v 9))) (.mul 20 (.v 11))) (.mul 395570 (.v 12))) (.mul 76939 (.v 14))) (.mul 103283 (.v 13))) (.k 0)
private noncomputable def fz154:FQC.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def fz155:FQC.R:=.le (.mul 2 (.v 5)) (.v 9)
private noncomputable def fz156:FQC.R:=.le (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def fz157:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 10))) (.mul 16010237 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4911539) (.v 14))) (.mul 20 (.v 11))) (.mul 395570 (.v 12))) (.mul 76939 (.v 15))) (.mul 103283 (.v 13))) (.k 0)
private noncomputable def fz158:FQC.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def fz159:FQC.R:=.le (.sub (.v 14) (.k 32)) (.v 10)
private noncomputable def fz160:FQC.R:=.le (.k 32) (.v 14)
private noncomputable def fz161:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 13)
private noncomputable def fz162:FQC.R:=.le (.sub (.mul 2 (.v 14)) (.v 0)) (.v 4)
private noncomputable def fz163:FQC.R:=.le (.add (.v 8) (.mul 2 (.v 14))) (.add (.v 3) (.mul 2 (.v 7)))
private noncomputable def fz164:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 9))) (.mul 16010237 (.v 6))) (.mul 5000000000 (.v 8))) (.mul (-4911539) (.v 13))) (.mul 20 (.v 10))) (.mul 395570 (.v 11))) (.mul 76939 (.v 14))) (.mul 103283 (.v 12))) (.k 0)
private noncomputable def fz165:FQC.R:=.le (.sub (.v 13) (.k 32)) (.v 9)
private noncomputable def fz166:FQC.R:=.le (.k 32) (.v 13)
private noncomputable def fz167:FQC.R:=.le (.sub (.mul 11 (.mul 4 (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul 15 (.k 32))) (.v 12)
private noncomputable def fz168:FQC.R:=.le (.sub (.add (.mul 2 (.v 13)) (.v 4)) (.v 0)) (.add (.mul 2 (.v 3)) (.mul 2 (.v 7)))
private noncomputable def fz169:FQC.R:=.le (.mul (-15) (.k 32)) (.v 12)
private noncomputable def fz170:FQC.R:=.le (.sub (.mul 2 (.v 13)) (.v 0)) (.v 4)
private noncomputable def fz171:FQC.R:=.le (.mul (-15) (.k 32)) (.v 13)
private noncomputable def fz172:FQC.R:=.le (.add (.mul 2 (.v 14)) (.v 8)) (.add (.v 7) (.v 4))
private noncomputable def fz173:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 10))) (.mul 16010237 (.v 6))) (.mul 5000000000 (.v 9))) (.mul (-4911539) (.v 14))) (.mul 20 (.v 11))) (.mul 395570 (.v 12))) (.mul 76939 (.v 16))) (.mul 103283 (.v 13))) (.k 0)
private noncomputable def fz174:FQC.R:=.le (.neg (.k 32)) (.v 16)
private noncomputable def fz175:FQC.R:=.le (.v 15) (.k 32)
private noncomputable def fz176:FQC.R:=.le (.mul (-10) (.k 32)) (.v 13)
private noncomputable def fz177:FQC.R:=.le (.mul 4 (.sub (.sub (.add (.v 8) (.mul 2 (.v 14))) (.v 7)) (.v 4))) (.v 15)
private noncomputable def fz178:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 9))) (.mul 16010237 (.v 6))) (.mul 5000000000 (.v 8))) (.mul (-4911539) (.v 13))) (.mul 20 (.v 10))) (.mul 395570 (.v 11))) (.mul 76939 (.v 15))) (.mul 103283 (.v 12))) (.k 0)
private noncomputable def fz179:FQC.R:=.le (.neg (.k 32)) (.v 15)
private noncomputable def fz180:FQC.R:=.le (.v 14) (.k 32)
private noncomputable def fz181:FQC.R:=.le (.mul (-10) (.k 32)) (.v 12)
private noncomputable def fz182:FQC.R:=.le (.sub (.mul 4 (.v 13)) (.mul 2 (.add (.v 4) (.v 0)))) (.v 14)
private noncomputable def fz183:FQC.R:=.le (.v 15) (.mul 2 (.k 32))
private noncomputable def fz184:FQC.R:=.le (.mul 2 (.k 32)) (.v 12)
private noncomputable def fz185:FQC.R:=.le (.k 0) (.v 16)
private noncomputable def fz186:FQC.R:=.le (.v 14) (.mul 2 (.k 32))
private noncomputable def fz187:FQC.R:=.le (.mul 2 (.k 32)) (.v 11)
private noncomputable def fz188:FQC.R:=.le (.k 0) (.v 15)
private noncomputable def fz189:FQC.R:=.le (.mul (-2) (.k 32)) (.v 12)
private noncomputable def fz190:FQC.R:=.le (.v 15) (.mul 3 (.k 32))
private noncomputable def fz191:FQC.R:=.le (.k 32) (.v 16)
private noncomputable def fz192:FQC.R:=.le (.mul 6 (.k 32)) (.v 13)
private noncomputable def fz193:FQC.R:=.le (.v 14) (.mul 3 (.k 32))
private noncomputable def fz194:FQC.R:=.le (.mul 6 (.k 32)) (.v 12)
private noncomputable def fz195:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 7))
private noncomputable def fz196:FQC.R:=.eq (.v 13) (.k 32)
private noncomputable def fz197:FQC.R:=.le (.mul 2 (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz198:FQC.R:=.le (.mul 3 (.k 32)) (.v 14)
private noncomputable def fz199:FQC.R:=.le (.mul 30 (.k 32)) (.v 12)
private noncomputable def fz200:FQC.R:=.le (.v 6) (.v 4)
private noncomputable def fz201:FQC.R:=.le (.sub (.v 15) (.k 32)) (.v 12)
private noncomputable def fz202:FQC.R:=.le (.sub (.v 15) (.mul 2 (.k 32))) (.v 16)
private noncomputable def fz203:FQC.R:=.le (.mul 2 (.k 32)) (.v 14)
private noncomputable def fz204:FQC.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 15))) (.v 13)
private noncomputable def fz205:FQC.R:=.le (.sub (.v 14) (.k 32)) (.v 11)
private noncomputable def fz206:FQC.R:=.le (.sub (.v 14) (.mul 2 (.k 32))) (.v 15)
private noncomputable def fz207:FQC.R:=.le (.add (.mul (-6) (.k 32)) (.mul 5 (.v 14))) (.v 12)
private noncomputable def fz208:FQC.R:=.eq (.v 9) (.v 13)
private noncomputable def fz209:FQC.R:=.eq (.v 13) (.mul 3 (.k 32))
private noncomputable def fz210:FQC.R:=.le (.mul 2 (.v 13)) (.mul 3 (.v 9))
private noncomputable def fz211:FQC.R:=.le (.v 14) (.sub (.mul 4 (.v 13)) (.k 32))
private noncomputable def fz212:FQC.R:=.le (.mul 4 (.v 13)) (.v 11)
private noncomputable def fz213:FQC.R:=.le (.mul 4 (.v 13)) (.v 14)
private noncomputable def fz214:FQC.R:=.le (.mul 4 (.k 32)) (.v 9)
private noncomputable def fz215:FQC.R:=.eq (.v 7) (.sub (.add (.mul 2 (.v 14)) (.v 8)) (.v 4))
private noncomputable def fz216:FQC.R:=.le (.mul 0 (.k 32)) (.v 13)
private noncomputable def fz217:FQC.R:=.le (.sub (.v 4) (.v 6)) (.mul 2 (.k 13))
private noncomputable def fz218:FQC.R:=.le (.mul 2 (.add (.k 13) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def fz219:FQC.R:=.le (.v 4) (.k 28)
private noncomputable def fz220:FQC.R:=.le (.mul (-13) (.k 32)) (.v 13)
private noncomputable def fz221:FQC.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def fz222:FQC.R:=.eq (.v 14) (.k 32)
private noncomputable def fz223:FQC.R:=.le (.k 2) (.v 9)
private noncomputable def fz224:FQC.R:=.le (.v 8) (.k 1)
private noncomputable def fz225:FQC.R:=.le (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0)))
private noncomputable def fz226:FQC.R:=.le (.mul (-13) (.k 32)) (.v 12)
private noncomputable def fz227:FQC.R:=.le (.mul (-3) (.k 32)) (.v 12)
private noncomputable def fz228:FQC.R:=.le (.v 3) (.k 20)
private noncomputable def fz229:FQC.R:=.le (.add (.k 20) (.k 1)) (.v 3)
private noncomputable def fz230:FQC.R:=.le (.mul (-3) (.k 32)) (.v 13)
private noncomputable def fz231:FQC.R:=.ge (.mul 2 (.sub (.mul 3 (.v 4)) (.mul 2 (.v 14)))) (.add (.mul 3 (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def fz232:FQC.R:=.le (.mul (-12) (.k 32)) (.v 13)
private noncomputable def fz233:FQC.R:=.le (.sub (.add (.mul 3 (.v 6)) (.v 2)) (.mul 2 (.v 0))) (.sub (.add (.add (.sub (.mul 2 (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8))
private noncomputable def fz234:FQC.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul 8366787 (.sub (.v 0) (.v 1))) (.mul 16316806 (.v 1))) (.mul (-25316356) (.v 2))) (.mul 5916181 (.v 3))) (.mul 6742597 (.sub (.v 4) (.v 5)))) (.mul (-12658178) (.v 6))) (.mul (-2450356) (.sub (.v 7) (.v 5)))) (.mul 1820678 (.v 11))) (.mul 16010237 (.v 6))) (.mul 5000000000 (.v 10))) (.mul (-4911539) (.v 15))) (.mul 20 (.v 12))) (.mul 395570 (.v 13))) (.mul 76939 (.v 16))) (.mul 103283 (.v 14))) (.k 0)
private noncomputable def fz235:FQC.R:=.le (.mul (-2) (.k 32)) (.v 16)
private noncomputable def fz236:FQC.R:=.le (.sub (.v 8) (.v 9)) (.v 8)
private noncomputable def fz237:FQC.R:=.le (.v 3) (.k 26)
private noncomputable def fz238:FQC.R:=.le (.add (.k 26) (.k 1)) (.v 3)
private noncomputable def fz239:FQC.R:=.le (.mul 5 (.v 7)) (.add (.add (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 4))) (.mul 2 (.v 6))) (.mul 5 (.v 0))) (.k 2))
private noncomputable def fz240:FQC.R:=.le (.mul (-9) (.k 32)) (.v 12)
private noncomputable def fz241:FQC.R:=.eq (.v 14) (.mul 2 (.k 32))
private noncomputable def fz242:FQC.R:=.eq (.v 10) (.v 14)
private noncomputable def fz243:FQC.R:=.le (.mul (-6) (.k 32)) (.v 13)
private noncomputable def fz244:FQC.R:=.eq (.v 14) (.mul 3 (.k 32))
private noncomputable def fz245:FQC.R:=.le (.mul 2 (.v 14)) (.mul 3 (.v 10))
private noncomputable def fz246:FQC.R:=.le (.mul 4 (.k 32)) (.v 14)
private noncomputable def fz247:FQC.R:=.le (.mul 4 (.k 32)) (.v 10)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3,fz4,fz5,fz6,fz7,fz8,fz9,fz10,fz11,fz12,fz13,fz14],[2,3572120,16066285,2396,32404915,599,40,20013596542,10004715676,2357838,8880267,16332715,(-11610488),1116812,198446]⟩,⟨[fz0,fz1,fz15,fz16,fz2,fz3,fz4,fz6,fz7,fz8,fz9,fz10,fz11,fz17,fz18],[4,7144240,2233624,2396,32131372,4792,64811028,80,40027190688,20009431352,4715676,17759336,32669024,2233815,396892]⟩,⟨[fz0,fz3,fz19,fz20,fz21,fz22],[0,4,4,4,1,4]⟩,⟨[fz0,fz1,fz15,fz2,fz4,fz6,fz7,fz8,fz23,fz9,fz19,fz24,fz20,fz25,fz26],[4,7144240,2233624,64798000,64811028,80,39999128058,20009431352,7456042,4715676,50425964,25212982,17759336,396892,2435435]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz4,fz6,fz28,fz23,fz29,fz30,fz25,fz31,fz32,fz33,fz34],[20,35721200,11168120,124082412,160656860,324055140,400,3953016,124094392,23578380,19625364,1984460,128047408,19834677,500306624,100047156760]⟩,⟨[fz0,fz1,fz15,fz2,fz35,fz4,fz6,fz36,fz8,fz9,fz25,fz31,fz32,fz33,fz37],[4,7144240,2233624,32131372,32669024,64811028,80,19995836008,13595344,4715676,396892,50425964,2004399,100851928,32666628]⟩,⟨[fz0,fz1,fz15,fz2,fz4,fz6,fz36,fz8,fz29,fz19,fz25,fz32,fz33,fz38,fz39,fz40],[4,7144240,2233624,115226360,64811028,80,19995836008,13595344,32669024,50425964,396892,18338911,50425964,32669024,27953348,83097384]⟩,⟨[fz0,fz1,fz15,fz16,fz2,fz4,fz6,fz36,fz8,fz25,fz31,fz32,fz33,fz41,fz42],[4,7144240,2233624,2396,64800396,64811028,80,19995836008,13595344,396892,50428360,10171655,100851928,4715676,32669024]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz3,fz4,fz5,fz6,fz36,fz8,fz21,fz25,fz41,fz43],[4,7144240,2233624,50425964,14372036,4792,39596848,25214180,80,19995836008,13595344,2435435,396892,4715676,42973516]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz4,fz5,fz6,fz36,fz8,fz29,fz21,fz25,fz33,fz44,fz45],[6,10716360,3350436,75638946,69247246,83239868,13976674,120,29993754012,20393016,7073514,17343829,595338,95371196,102451898,54762706]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz4,fz5,fz6,fz36,fz8,fz29,fz21,fz25,fz33,fz44,fz45],[6,10716360,3350436,75638946,69247246,83239868,13976674,120,29993754012,20393016,7073514,17343829,595338,95371196,102451898,54762706]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz4,fz5,fz6,fz36,fz8,fz29,fz21,fz25,fz33,fz44,fz45],[6,10716360,3350436,75638946,69247246,83239868,13976674,120,29993754012,20393016,7073514,17343829,595338,95371196,102451898,54762706]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz4,fz5,fz6,fz36,fz8,fz29,fz21,fz25,fz33,fz44,fz45],[6,10716360,3350436,75638946,69247246,83239868,13976674,120,29993754012,20393016,7073514,17343829,595338,95371196,102451898,54762706]⟩,⟨[fz0,fz1,fz15,fz27,fz2,fz4,fz5,fz6,fz36,fz8,fz29,fz21,fz25,fz33,fz44,fz45],[6,10716360,3350436,75638946,69247246,83239868,13976674,120,29993754012,20393016,7073514,17343829,595338,95371196,102451898,54762706]⟩,⟨[fz0,fz1,fz15,fz2,fz4,fz6,fz36,fz9,fz21,fz25,fz46,fz47,fz48,fz49,fz50],[4,7144240,2233624,64800396,64811028,80,20009431352,4715676,2435435,396892,42973516,100851928,25214180,27190688,50425964]⟩,⟨[fz0,fz1,fz15,fz2,fz4,fz6,fz7,fz8,fz9,fz25,fz31,fz32,fz51,fz52,fz33],[1,1786060,558406,16200099,16202757,20,9997918004,5002357838,1178919,99223,12606491,2542764,8167256,599,25212383]⟩,⟨[fz0,fz21,fz52,fz47,fz50,fz53],[0,1,4,(-4),4,4]⟩,⟨[fz0,fz1,fz15,fz16,fz2,fz4,fz6,fz36,fz9,fz25,fz32,fz51,fz47,fz49,fz54],[4,7144240,2233624,2396,64800396,64811028,80,20009431352,4715676,396892,10171655,32669024,100851928,27190688,50428360]⟩,⟨[fz153,fz36,fz154,fz76,fz27,fz2,fz90,fz5,fz1,fz139,fz155,fz21,fz156,fz33,fz44,fz45],[12,21848136,4746840,923268,151898136,3000,128866376,33466148,240,59974246554,25753446,27837695,1239396,169931680,169946080,84973040]⟩,⟨[fz153,fz36,fz154,fz76,fz27,fz2,fz90,fz5,fz1,fz139,fz155,fz21,fz156,fz33,fz44,fz45],[12,21848136,4746840,923268,151898136,3000,128866376,33466148,240,59974246554,25753446,27837695,1239396,169931680,169946080,84973040]⟩,⟨[fz153,fz36,fz154,fz76,fz27,fz2,fz90,fz5,fz1,fz139,fz155,fz21,fz156,fz33,fz44,fz45],[12,21848136,4746840,923268,151898136,3000,128866376,33466148,240,59974246554,25753446,27837695,1239396,169931680,169946080,84973040]⟩,⟨[fz153,fz36,fz154,fz76,fz27,fz2,fz90,fz5,fz1,fz139,fz155,fz21,fz156,fz33,fz44,fz45],[12,21848136,4746840,923268,151898136,3000,128866376,33466148,240,59974246554,25753446,27837695,1239396,169931680,169946080,84973040]⟩,⟨[fz153,fz36,fz154,fz76,fz27,fz2,fz90,fz5,fz1,fz139,fz155,fz21,fz156,fz33,fz44,fz45],[12,21848136,4746840,923268,151898136,3000,128866376,33466148,240,59974246554,25753446,27837695,1239396,169931680,169946080,84973040]⟩,⟨[fz164,fz142,fz76,fz97,fz90,fz5,fz36,fz7,fz140,fz158,fz165,fz166,fz58,fz21,fz167,fz168],[12,4746840,923268,44745332,128866376,33466148,240,120033454748,60000000000,84961640,21848136,132855748,40224708,27837695,1239396,84973040]⟩,⟨[fz164,fz142,fz76,fz97,fz90,fz5,fz36,fz7,fz140,fz158,fz165,fz166,fz58,fz21,fz167,fz168],[12,4746840,923268,44745332,128866376,33466148,240,120033454748,60000000000,84961640,21848136,132855748,40224708,27837695,1239396,84973040]⟩,⟨[fz164,fz142,fz76,fz97,fz90,fz5,fz36,fz7,fz140,fz158,fz165,fz166,fz58,fz63,fz169,fz170],[12,4746840,923268,44745332,128866376,33466148,240,120033454748,60000000000,84961640,21848136,132855748,40224708,1015469,1239396,84973040]⟩,⟨[fz164,fz139,fz2,fz90,fz5,fz36,fz7,fz140,fz158,fz58,fz69,fz196,fz187,fz160,fz194,fz197],[3,5462034,31300187,32216594,8366537,60,29998306760,15000000000,11183483,31299437,(-1015469),14734617,1186710,230817,309849,21243260]⟩,⟨[fz164,fz139,fz16,fz2,fz80,fz90,fz5,fz36,fz7,fz140,fz69,fz81,fz196,fz96,fz198,fz199],[3,5462034,10056177,750,360,32215874,8365817,60,29987123277,15000000000,(-1015469),21242900,14734617,1186710,230817,309849]⟩,⟨[fz164,fz75,fz196],[0,1,1]⟩,⟨[fz164,fz139,fz142,fz76,fz16,fz2,fz90,fz5,fz36,fz7,fz140,fz196,fz105,fz226,fz33,fz108],[12,21848136,4746840,923268,125197748,3000,128866376,33466148,240,119948493108,60000000000,58938468,(-1015469),1239396,169931680,84973040]⟩,⟨[fz164,fz139,fz142,fz3,fz90,fz5,fz36,fz7,fz140,fz58,fz196,fz110,fz14,fz227,fz127,fz228],[8,14565424,3164560,178845292,127644500,64044348,160,79965662072,40000000000,125198748,39292312,(-11110375),615512,826264,98382276,125200748]⟩,⟨[fz164,fz139,fz142,fz2,fz90,fz36,fz7,fz140,fz196,fz110,fz14,fz227,fz33,fz229,fz113,fz114],[1,1820678,395570,8366787,7950019,20,9995707759,5000000000,4911539,612589,76939,103283,25316356,8366537,7644300,3352059]⟩]
private theorem fzk0:FQC.allOk 15 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz55,fz15,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz28,fz9,fz56,fz57,fz58,fz59,fz60,fz61],[5,2792030,36293577,70674311,62674874,18338911,100,50032131379,25011789190,14180453,5894595,8930300,35594271,38528813,496115,12177175,14180453]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz56,fz57,fz58,fz21,fz59,fz62],[12,6700872,7694048,214995796,161764060,32669024,240,119975016048,60028294056,14147028,21432720,130803700,171879688,28793063,1190676,85947032]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz28,fz9,fz56,fz57,fz58,fz21,fz59,fz61],[20,11168120,213366488,243730284,240957756,83097384,400,200216201176,100047156760,85947032,23578380,35721200,103410124,85923072,12177175,1984460,85947032]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz56,fz57,fz58,fz21,fz59,fz62],[12,6700872,7694048,214995796,161764060,32669024,240,119975016048,60028294056,14147028,21432720,130803700,171879688,28793063,1190676,85947032]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz56,fz57,fz58,fz63,fz64,fz60],[12,6700872,7694048,214995796,161764060,32669024,240,119975016048,60028294056,14147028,21432720,130803700,171879688,1083017,1190676,85947032]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz28,fz9,fz56,fz57,fz58,fz65,fz66,fz64,fz67],[2,1116812,16328858,35296401,26599671,40,20016502588,10004715676,6888860,2357838,3572120,6929326,20313732,5805843,907791,198446,6888860]⟩,⟨[fz55,fz1,fz2,fz79,fz80,fz4,fz6,fz7,fz8,fz9,fz58,fz69,fz81,fz82,fz83,fz84],[3,5358180,68991963,2030374,4083628,48608271,60,29993754012,15007073514,3536757,44893434,(-1083017),15372756,15630771,1675218,297669]⟩,⟨[fz55,fz87,fz82],[0,1,1]⟩,⟨[fz55,fz3,fz97,fz68,fz90,fz5,fz57,fz98,fz99,fz100],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz55,fz3,fz97,fz68,fz90,fz5,fz57,fz98,fz99,fz101],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz55,fz1,fz3,fz90,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz102,fz98,fz99,fz103,fz13,fz104],[12,21432720,756268968,116409924,68095664,240,119975016048,60028294056,14147028,180224260,300947408,121373672,349027264,(-121373672),77317139,6700872,1190676]⟩,⟨[fz55,fz1,fz15,fz3,fz90,fz6,fz7,fz8,fz28,fz9,fz57,fz58,fz102,fz99,fz105,fz106,fz107],[4,7144240,2233624,77576024,3330652,80,40098089984,20009431352,35472656,4715676,118245964,6671936,34070840,(-69543496),11229577,396892,87256816]⟩,⟨[fz55,fz1,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz29,fz58,fz99,fz82,fz105,fz106,fz108,fz39],[4,7144240,2233624,42103368,165652324,64811028,80,39991672016,20009431352,32669024,100851928,32669024,86179076,(-5805843),396892,83097384,27953348]⟩,⟨[fz55,fz1,fz15,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz58,fz82,fz105,fz106,fz108,fz41],[12,21432720,6700872,93641080,300942828,161764060,32669024,240,119975016048,60028294056,171879688,62523084,(-1083017),1190676,85947032,14147028]⟩,⟨[fz55,fz1,fz16,fz2,fz4,fz6,fz7,fz8,fz28,fz9,fz57,fz58,fz102,fz99,fz109,fz13,fz76],[20,35721200,213366488,326827668,157860372,400,199966909024,100047156760,2849648,23578380,67688924,169020456,83097384,(-85947032),12519477,11168120,1984460]⟩,⟨[fz55,fz1,fz15,fz3,fz90,fz6,fz7,fz8,fz28,fz9,fz57,fz58,fz102,fz99,fz110,fz111,fz112],[12,21432720,6700872,1105296232,184505588,240,120817810848,60028294056,280931600,14147028,878278788,369043072,189469336,(-470400936),77317139,1190676,698054528]⟩,⟨[fz55,fz1,fz15,fz2,fz4,fz6,fz7,fz8,fz9,fz57,fz102,fz99,fz110,fz111,fz113,fz114,fz33],[4,7144240,2233624,32131372,32142004,80,39991672016,20009431352,4715676,11827996,16334512,(-16334512),2361413,396892,77617248,76192424,35513880]⟩,⟨[fz55,fz27,fz57,fz99,fz110,fz114,fz115,fz48],[0,10,12,(-6),1,10,(-6),2]⟩,⟨[fz55,fz1,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz29,fz58,fz99,fz82,fz110,fz111,fz116,fz39],[4,7144240,2233624,42103368,165652324,64811028,80,39991672016,20009431352,32669024,100851928,32669024,86179076,(-5805843),396892,83097384,27953348]⟩,⟨[fz55,fz1,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz58,fz82,fz110,fz111,fz116,fz117,fz41],[4,7144240,2233624,9434344,165652324,64811028,80,39991672016,20009431352,100851928,20841028,(-5805843),396892,50428360,32669024,4715676]⟩,⟨[fz55,fz1,fz15,fz3,fz90,fz5,fz6,fz7,fz8,fz29,fz58,fz99,fz82,fz110,fz111,fz116,fz118],[4,7144240,2233624,527846732,43518984,108330012,80,39991672016,20009431352,4715676,195378612,4715676,30272380,(-25900009),396892,135520700,297036688]⟩,⟨[fz55,fz1,fz15,fz2,fz4,fz5,fz6,fz7,fz8,fz29,fz58,fz99,fz82,fz110,fz111,fz119,fz120],[2,3572120,1116812,52080650,27281262,5124252,40,19995836008,10004715676,2357838,29928956,2357838,15136190,3990083,198446,18719596,17323514]⟩,⟨[fz55,fz1,fz2,fz4,fz6,fz28,fz9,fz29,fz58,fz121,fz99,fz122,fz82,fz123,fz13,fz124,fz34],[84,150029040,2036142780,1361031588,1680,190334816,40924740,58104456,1493614328,236598176,577564168,108485336,646397220,(-121922703),46906104,8334732,420198058392]⟩,⟨[fz55,fz1,fz27,fz3,fz68,fz4,fz6,fz36,fz8,fz9,fz57,fz99,fz122,fz123,fz13,fz124,fz125],[4,7144240,51445892,158349656,32131372,64811028,80,19995836008,13595344,4715676,43421716,(-32131372),64800396,(-5805843),2233624,396892,111303804]⟩,⟨[fz55,fz1,fz16,fz2,fz4,fz6,fz36,fz8,fz9,fz99,fz82,fz123,fz13,fz124,fz126,fz127,fz33],[4,7144240,77617248,64800396,64811028,80,19995836008,13595344,4715676,16334512,53510052,(-5805843),2233624,396892,16334512,34093848,100851928]⟩,⟨[fz55,fz1,fz2,fz4,fz6,fz36,fz9,fz58,fz99,fz82,fz123,fz13,fz124,fz127,fz47,fz115,fz49],[4,7144240,207755692,64811028,80,20009431352,4715676,142955296,32669024,86179076,(-5805843),2233624,396892,83097384,(-42103368),32669024,27190688]⟩,⟨[fz55,fz1,fz2,fz4,fz6,fz36,fz8,fz29,fz58,fz99,fz122,fz128,fz82,fz123,fz13,fz124,fz129],[4,7144240,79826331,64811028,80,19995836008,13595344,4715676,8713585,4715676,27317798,127110,30780820,(-5805843),2233624,396892,17132849]⟩,⟨[fz55,fz3,fz29,fz58,fz121,fz99,fz130,fz39],[0,3,1,3,1,2,2,1]⟩,⟨[fz55,fz1,fz2,fz4,fz6,fz36,fz8,fz58,fz121,fz99,fz82,fz123,fz13,fz124,fz130,fz131,fz41],[4,7144240,97085542,64811028,80,19995836008,13595344,100725566,22729232,50428360,30780820,(-5805843),2233624,396892,17759336,126362,4715676]⟩,⟨[fz55,fz3,fz29,fz58,fz121,fz99,fz130,fz39],[0,3,1,3,1,2,2,1]⟩,⟨[fz55,fz1,fz2,fz4,fz6,fz36,fz8,fz58,fz121,fz99,fz82,fz123,fz13,fz124,fz130,fz131,fz41],[4,7144240,97085542,64811028,80,19995836008,13595344,100725566,22729232,50428360,30780820,(-5805843),2233624,396892,17759336,126362,4715676]⟩,⟨[fz55,fz1,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz9,fz58,fz121,fz99,fz122,fz82,fz132,fz133],[4,7144240,2233624,35013224,61945956,64811028,80,39991672016,20009431352,4715676,29814584,4969896,14909688,17759336,30780820,5805843,396892]⟩]
private theorem fzk1:FQC.allOk 16 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz55,fz1,fz16,fz2,fz68,fz4,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz69,fz13,fz70,fz71,fz72],[10,17860600,63709728,164838658,42973516,120478878,41548692,200,99979180040,50023578380,11789190,33844462,85935052,25038954,5584060,10743379,992230,10743379]⟩,⟨[fz55,fz1,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz69,fz13,fz70,fz71,fz73],[3,5358180,1923512,53748949,40441015,8167256,60,29993754012,15007073514,3536757,27342745,42969922,(-1083017),1675218,10743379,297669,10743379]⟩,⟨[fz55,fz1,fz16,fz2,fz68,fz4,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz69,fz74,fz75,fz76,fz72],[10,17860600,63709728,164838658,42973516,120478878,41548692,200,99979180040,50023578380,11789190,33844462,85935052,25038954,10743379,5584060,992230,10743379]⟩,⟨[fz55,fz1,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz69,fz74,fz75,fz76,fz73],[3,5358180,1923512,53748949,40441015,8167256,60,29993754012,15007073514,3536757,27342745,42969922,(-1083017),10743379,1675218,297669,10743379]⟩,⟨[fz55,fz1,fz16,fz2,fz68,fz4,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz69,fz77,fz75,fz78,fz72],[10,17860600,63709728,164838658,42973516,120478878,41548692,200,99979180040,50023578380,11789190,33844462,85935052,25038954,10743379,5584060,992230,10743379]⟩,⟨[fz55,fz1,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz57,fz58,fz69,fz77,fz75,fz78,fz73],[3,5358180,1923512,53748949,40441015,8167256,60,29993754012,15007073514,3536757,27342745,42969922,(-1083017),10743379,1675218,297669,10743379]⟩,⟨[fz55,fz16,fz2,fz68,fz4,fz5,fz6,fz7,fz8,fz9,fz56,fz58,fz85,fz81,fz86,fz87,fz88,fz72],[6,39177048,90915903,25308504,79799013,17417529,120,59987508024,30014147028,7073514,10716360,50609820,7353151,792676,3350436,30071826,595338,6327126]⟩,⟨[fz55,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz58,fz69,fz81,fz86,fz87,fz88,fz73,fz89],[3,32242776,38589317,40441015,8167256,60,29993754012,15007073514,3536757,12650658,(-1083017),15159632,1675218,2381661,297669,3163563,(-5358180)]⟩,⟨[fz55,fz3,fz90,fz4,fz5,fz6,fz7,fz8,fz9,fz58,fz69,fz86,fz88,fz73,fz91,fz92,fz93],[3,1923512,55672461,96113476,8167256,60,29993754012,15007073514,3536757,44893434,(-1083017),1675218,297669,10743379,(-595601),1786060,7579816]⟩,⟨[fz55,fz2,fz79,fz80,fz4,fz6,fz7,fz8,fz9,fz58,fz69,fz81,fz88,fz91,fz92,fz94,fz95],[3,68991963,2030374,4083628,48608271,60,29993754012,15007073514,3536757,44893434,(-1083017),15372756,297669,(-595601),1786060,1675218,1488345]⟩,⟨[fz55,fz16,fz2,fz4,fz5,fz6,fz7,fz8,fz9,fz56,fz58,fz69,fz81,fz86,fz88,fz73,fz96],[3,32242776,38589317,40441015,8167256,60,29993754012,15007073514,3536757,2976519,12650658,(-1083017),15159632,1675218,297669,3163563,2381661]⟩,⟨[fz173,fz36,fz97,fz68,fz90,fz5,fz1,fz7,fz155,fz28,fz160,fz58,fz69,fz6,fz174,fz175,fz176,fz177],[1,1820678,896343,950,12155082,4205063,20,10008450865,5000000000,4247702,3585765,3352059,2493945,395570,76939,1062163,103283,1062163]⟩,⟨[fz173,fz36,fz97,fz68,fz90,fz5,fz1,fz7,fz155,fz28,fz160,fz58,fz69,fz183,fz184,fz185,fz143,fz177],[1,1820678,896343,950,12155082,4205063,20,10008450865,5000000000,4247702,3585765,3352059,2493945,1062163,395570,76939,103283,1062163]⟩,⟨[fz173,fz36,fz97,fz68,fz90,fz5,fz1,fz7,fz155,fz28,fz160,fz58,fz69,fz190,fz184,fz191,fz192,fz177],[1,1820678,896343,950,12155082,4205063,20,10008450865,5000000000,4247702,3585765,3352059,2493945,1062163,395570,76939,103283,1062163]⟩,⟨[fz173,fz97,fz90,fz5,fz1,fz200,fz7,fz155,fz28,fz159,fz58,fz85,fz81,fz201,fz202,fz203,fz204,fz177],[2,1205824,21816219,5916181,40,950,20015149694,10000000000,7911392,3641356,6705068,2298641,975570,791140,153878,9641062,206566,1977848]⟩,⟨[fz234,fz3,fz29,fz58,fz121,fz99,fz130,fz39],[0,3,1,3,1,2,2,1]⟩,⟨[fz234,fz1,fz235,fz90,fz6,fz36,fz8,fz236,fz58,fz121,fz99,fz82,fz123,fz13,fz124,fz33,fz41,fz237],[8,14565424,615512,63600152,160,39982831036,17168964,17168964,73691856,46875384,123457188,98705152,(-25963585),3164560,826264,128838992,17168964,56524892]⟩,⟨[fz234,fz3,fz29,fz58,fz121,fz99,fz130,fz39],[0,3,1,3,1,2,2,1]⟩,⟨[fz234,fz1,fz235,fz90,fz6,fz36,fz8,fz236,fz58,fz121,fz99,fz82,fz123,fz13,fz124,fz33,fz41,fz237],[8,14565424,615512,63600152,160,39982831036,17168964,17168964,73691856,46875384,123457188,98705152,(-25963585),3164560,826264,128838992,17168964,56524892]⟩]
private theorem fzk2:FQC.allOk 17 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz55,fz1,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz9,fz58,fz121,fz99,fz122,fz82,fz64,fz134],[4,7144240,2233624,35013224,61945956,64811028,80,39991672016,20009431352,4715676,29814584,4969896,14909688,17759336,30780820,396892,5805843]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz28,fz9,fz58,fz121,fz102,fz99,fz135,fz89,fz136],[4,2233624,24311398,80388906,41587656,80,40000893491,20009431352,3073825,4715676,51331359,4173159,11611686,(-2166034),(-7327916),(-7144240),396892]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz28,fz9,fz58,fz121,fz102,fz99,fz91,fz92,fz136],[12,6700872,72934194,241166718,124762968,240,120002680473,60028294056,9221475,14147028,153994077,12519477,34835058,(-6498102),(-14839508),7144240,1190676]⟩,⟨[fz55,fz15,fz16,fz2,fz4,fz6,fz7,fz8,fz28,fz9,fz58,fz121,fz102,fz99,fz137,fz96,fz136],[4,2233624,24311398,80388906,41587656,80,40000893491,20009431352,3073825,4715676,51331359,4173159,11611686,(-2166034),183676,7144240,396892]⟩,⟨[fz147,fz1,fz15,fz148,fz2,fz90,fz6,fz36,fz8,fz29,fz19,fz25,fz32,fz33,fz38,fz39,fz40],[2,3641356,791140,153878,42049930,15900038,40,9995707759,4292241,16733074,25316356,206566,9413585,25316356,16733074,16733074,42050630]⟩,⟨[fz157,fz154,fz148,fz97,fz90,fz5,fz1,fz7,fz155,fz158,fz28,fz159,fz160,fz58,fz161,fz162,fz163],[1,395570,76939,1775601,11715453,3765434,20,10006694249,5000000000,2197195,2929765,1820678,7164959,3352059,103283,2198145,2929765]⟩,⟨[fz157,fz154,fz148,fz97,fz68,fz90,fz5,fz1,fz7,fz155,fz28,fz159,fz160,fz58,fz21,fz161,fz163],[4,1582280,307756,3585372,3800,48620328,16820252,80,40033803460,20000000000,16990808,7282712,21625772,13408236,2198145,413132,16994608]⟩,⟨[fz157,fz154,fz148,fz2,fz90,fz1,fz7,fz155,fz158,fz28,fz159,fz160,fz58,fz65,fz66,fz171,fz172],[2,791140,153878,6326512,21816219,40,20018989144,10000000000,6778676,6931650,3641356,7681578,13257662,5916181,637363,206566,6931650]⟩,⟨[fz178,fz139,fz97,fz90,fz5,fz36,fz7,fz140,fz158,fz166,fz58,fz69,fz1,fz179,fz180,fz181,fz182],[3,5462034,11186333,32216594,8366537,60,30008363687,15000000000,21240410,27751903,10056177,(-1015469),1186710,230817,10621630,309849,10621630]⟩,⟨[fz178,fz139,fz97,fz90,fz5,fz36,fz7,fz140,fz158,fz166,fz58,fz69,fz186,fz187,fz188,fz189,fz182],[3,5462034,11186333,32216594,8366537,60,30008363687,15000000000,21240410,27751903,10056177,(-1015469),10621630,1186710,230817,309849,10621630]⟩,⟨[fz178,fz139,fz27,fz97,fz90,fz5,fz36,fz7,fz140,fz166,fz69,fz193,fz187,fz57,fz194,fz182,fz195],[3,5462034,11184233,42482920,32216594,8366537,60,29987123277,15000000000,70232723,(-1015469),21241835,1186710,230817,309849,21241835,21240410]⟩,⟨[fz178,fz2,fz90,fz5,fz36,fz7,fz140,fz158,fz58,fz69,fz81,fz205,fz206,fz75,fz207,fz182,fz208],[3,4123383,32216594,8366537,60,29988930588,15000000000,1807311,10056177,(-1015469),15309716,1186710,230817,2594505,309849,2966772,(-5462034)]⟩,⟨[fz178,fz27,fz90,fz5,fz36,fz7,fz140,fz158,fz58,fz69,fz205,fz206,fz207,fz182,fz209,fz210,fz211],[3,11186333,32216594,8366537,60,30008363687,15000000000,21240410,21242510,(-1015469),1186710,230817,309849,10621630,(-773827),1820678,7654858]⟩,⟨[fz178,fz16,fz2,fz80,fz90,fz5,fz36,fz7,fz140,fz69,fz81,fz206,fz207,fz209,fz210,fz212,fz213],[3,10056177,750,360,32215874,8365817,60,29987123277,15000000000,(-1015469),21242900,230817,309849,(-773827),1820678,1186710,1780062]⟩,⟨[fz178,fz2,fz90,fz5,fz36,fz7,fz140,fz158,fz165,fz58,fz69,fz81,fz205,fz206,fz207,fz182,fz214],[3,4123383,32216594,8366537,60,29988930588,15000000000,1807311,2867529,10056177,(-1015469),15309716,1186710,230817,309849,2966772,2594505]⟩,⟨[fz157,fz3,fz97,fz68,fz90,fz5,fz160,fz98,fz215,fz100],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz157,fz3,fz97,fz68,fz90,fz5,fz160,fz98,fz215,fz101],[0,14,6,1,2,2,2,5,(-1),1]⟩,⟨[fz157,fz36,fz148,fz97,fz68,fz90,fz1,fz7,fz155,fz28,fz160,fz58,fz102,fz215,fz103,fz6,fz216],[4,7282712,307756,3585372,3800,65440580,80,39983342704,20000000000,170556,14343060,30228488,16820252,(-16994608),2493945,1582280,413132]⟩,⟨[fz157,fz27,fz3,fz97,fz68,fz90,fz5,fz160,fz215,fz105,fz217],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fz157,fz3,fz68,fz90,fz5,fz160,fz58,fz215,fz105,fz218,fz219],[0,14,6,2,2,12,6,(-6),1,6,16]⟩,⟨[fz157,fz36,fz154,fz148,fz90,fz1,fz7,fz155,fz160,fz102,fz215,fz105,fz220,fz33,fz221,fz107,fz150],[2,3641356,791140,153878,32633112,40,19991415518,10000000000,6909996,8366537,(-8366537),1225178,206566,17166564,15288600,15070655,16732574]⟩,⟨[fz157,fz36,fz154,fz148,fz97,fz90,fz5,fz1,fz28,fz215,fz222,fz105,fz220,fz33,fz221,fz107,fz223],[12,21848136,4746840,923268,17165964,134589364,39189136,240,17168964,(-17168964),24600540,1846025,1239396,112704800,96582808,40224708,60000000000]⟩,⟨[fz157,fz36,fz154,fz148,fz90,fz1,fz7,fz155,fz215,fz222,fz105,fz220,fz33,fz221,fz107,fz151,fz224],[4,7282712,1582280,307756,31800076,80,39982831036,20000000000,33466148,86578452,(-5916181),413132,101265424,97509496,13408236,33467148,33466148]⟩,⟨[fz157,fz27,fz3,fz97,fz90,fz5,fz160,fz215,fz105,fz107,fz146],[0,10,14,6,2,2,12,(-6),1,10,6]⟩,⟨[fz157,fz27,fz3,fz90,fz5,fz160,fz215,fz105,fz107,fz225],[0,7,5,2,2,6,(-3),1,1,3]⟩,⟨[fz157,fz27,fz160,fz215,fz105,fz115,fz48,fz107],[0,10,12,(-6),1,(-6),2,10]⟩,⟨[fz157,fz36,fz154,fz148,fz2,fz90,fz1,fz139,fz58,fz215,fz222,fz105,fz220,fz47,fz115,fz49,fz108],[4,7282712,1582280,307756,130976644,31800076,80,20000000000,97509496,33466148,86578452,(-5916181),413132,3755928,33466148,17168964,84101260]⟩,⟨[fz157,fz36,fz97,fz68,fz90,fz1,fz7,fz155,fz28,fz160,fz58,fz102,fz215,fz109,fz6,fz179,fz143],[4,7282712,3585372,3800,65440580,80,39983342704,20000000000,170556,14343060,30228488,16820252,(-16994608),2493945,1582280,307756,413132]⟩,⟨[fz157,fz27,fz3,fz97,fz68,fz90,fz5,fz160,fz215,fz110,fz125],[0,10,14,6,6,2,2,12,(-6),1,10]⟩,⟨[fz157,fz68,fz160,fz215,fz110,fz229,fz112],[0,4,8,(-4),1,4,8]⟩,⟨[fz157,fz27,fz160,fz215,fz110,fz115,fz48,fz114],[0,10,12,(-6),1,(-6),2,10]⟩,⟨[fz157,fz36,fz154,fz2,fz90,fz1,fz139,fz58,fz215,fz222,fz110,fz188,fz230,fz47,fz115,fz49,fz116],[4,7282712,1582280,130976644,31800076,80,20000000000,97509496,33466148,86578452,(-5916181),307756,413132,3755928,33466148,17168964,84101260]⟩]
private theorem fzk3:FQC.allOk 16 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz138,fz139,fz3,fz90,fz5,fz36,fz7,fz140,fz141,fz10,fz11,fz12,fz1,fz13,fz6],[1,1820678,700,7950319,300,20,10004292591,5000000000,250,4292291,8365637,(-5915581),395570,76939,103283]⟩,⟨[fz138,fz139,fz142,fz143,fz16,fz79,fz90,fz36,fz7,fz140,fz141,fz10,fz11,fz17,fz144],[4,7282712,1582280,307756,1000,1400,31800076,80,40017165164,20000000000,1000,17166564,33466148,2197993,413132]⟩,⟨[fz138,fz3,fz19,fz20,fz21,fz22],[0,4,4,4,1,4]⟩,⟨[fz138,fz139,fz142,fz143,fz27,fz2,fz90,fz36,fz7,fz140,fz19,fz24,fz20,fz145,fz26],[4,7282712,1582280,307756,16299584,17165164,31800076,80,39982831036,20000000000,34333128,33466148,17168964,413132,2198145]⟩,⟨[fz138,fz139,fz142,fz143,fz27,fz2,fz90,fz5,fz36,fz23,fz145,fz31,fz32,fz33,fz146],[3,5462034,1186710,230817,21023515,750,27924353,4074296,60,12876723,309849,16951019,2589146,59651884,15000000000]⟩,⟨[fz138,fz139,fz142,fz143,fz35,fz90,fz36,fz68,fz140,fz145,fz31,fz32,fz46,fz33,fz37],[2,3641356,791140,153878,16733574,15900038,40,9995707759,4292241,206566,25316356,1046923,500,50632712,16732374]⟩,⟨[fz138,fz139,fz142,fz143,fz16,fz2,fz90,fz36,fz68,fz140,fz145,fz31,fz32,fz33,fz42],[4,7282712,1582280,307756,2400,33467148,31800076,80,19991415518,8584482,413132,50635112,10460633,101265424,33466148]⟩,⟨[fz138,fz3,fz90,fz5,fz43,fz149,fz150],[0,4,1,1,1,2,3]⟩,⟨[fz138,fz139,fz142,fz143,fz3,fz90,fz36,fz68,fz140,fz19,fz24,fz145,fz31,fz43,fz151],[2,3641356,791140,153878,12129886,15900038,40,9995707759,4292241,20920066,20921266,206566,4396290,4188192,16732374]⟩,⟨[fz138,fz139,fz142,fz143,fz27,fz2,fz90,fz36,fz68,fz140,fz21,fz145,fz33,fz43,fz152],[4,7282712,1582280,307756,50632712,33467148,31800076,80,19991415518,8584482,2198145,413132,101265424,17168964,50635112]⟩,⟨[fz138,fz139,fz142,fz143,fz2,fz90,fz36,fz68,fz21,fz145,fz46,fz47,fz48,fz49,fz50],[4,7282712,1582280,307756,33467148,31800076,80,20000000000,2198145,413132,42486520,101265424,25317556,17168964,50632712]⟩,⟨[fz138,fz139,fz142,fz143,fz2,fz90,fz36,fz7,fz140,fz145,fz31,fz32,fz51,fz52,fz33],[4,7282712,1582280,307756,33467148,31800076,80,39982831036,20000000000,413132,50632712,10460033,33466148,2400,101263024]⟩,⟨[fz138,fz21,fz52,fz47,fz50,fz53],[0,1,4,(-4),4,4]⟩,⟨[fz138,fz139,fz142,fz143,fz16,fz2,fz90,fz36,fz68,fz145,fz32,fz51,fz47,fz49,fz54],[4,7282712,1582280,307756,2400,33467148,31800076,80,20000000000,413132,10460633,33466148,101265424,17168964,50635112]⟩]
private theorem fzk4:FQC.allOk 14 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz164,fz139,fz142,fz16,fz2,fz90,fz5,fz36,fz7,fz140,fz196,fz110,fz14,fz227,fz33,fz116],[12,21848136,4746840,125197748,3000,128866376,33466148,240,119948493108,60000000000,58938468,(-1015469),923268,1239396,169931680,84973040]⟩,⟨[fz164,fz139,fz142,fz76,fz2,fz90,fz36,fz7,fz140,fz158,fz58,fz122,fz239,fz196,fz132,fz240],[12,21848136,4746840,923268,56524892,95400228,240,119957145552,60000000000,8652444,56521892,59655484,8148592,91532836,17748543,1239396]⟩,⟨[fz164,fz139,fz142,fz76,fz2,fz90,fz36,fz7,fz140,fz158,fz58,fz122,fz239,fz196,fz169,fz134],[12,21848136,4746840,923268,56524892,95400228,240,119957145552,60000000000,8652444,56521892,59655484,8148592,91532836,1239396,17748543]⟩]
private theorem fzk5:FQC.allOk 15 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz157,fz36,fz148,fz16,fz90,fz1,fz7,fz28,fz58,fz231,fz215,fz222,fz123,fz6,fz232,fz33,fz223],[12,21848136,923268,56524892,95400228,240,25753446,25753446,25750446,42050630,100398444,91532836,(-17748543),4746840,1239396,252292380,60000000000]⟩,⟨[fz157,fz36,fz148,fz68,fz90,fz1,fz139,fz155,fz215,fz222,fz123,fz6,fz232,fz33,fz126,fz233,fz125],[8,14565424,615512,80777922,63600152,160,39982831036,17168964,(-6922813),25446686,(-11832362),3164560,826264,169063700,40387961,33467148,53362807]⟩,⟨[fz157,fz36,fz148,fz16,fz2,fz90,fz1,fz139,fz155,fz215,fz222,fz123,fz6,fz232,fz33,fz126,fz127],[4,7282712,307756,30577200,33467148,31800076,80,19991415518,8584482,16733074,53112304,(-5916181),1582280,413132,101265424,16733074,33902038]⟩,⟨[fz157,fz27,fz68,fz160,fz231,fz33,fz129,fz125],[0,19,6,8,2,3,3,12]⟩,⟨[fz157,fz36,fz148,fz2,fz90,fz1,fz139,fz155,fz231,fz215,fz222,fz123,fz6,fz232,fz33,fz129,fz127],[36,65544408,2769804,250404496,286200684,720,179922739662,77260338,100398444,301195332,377612292,(-53245629),14240520,3718188,1036586564,125197748,154520676]⟩,⟨[fz157,fz36,fz148,fz16,fz2,fz90,fz1,fz139,fz155,fz160,fz215,fz123,fz6,fz232,fz33,fz130,fz238],[2,3641356,153878,15288600,16733574,15900038,40,9995707759,4292241,7345886,(-8584482),5517419,791140,206566,50632712,8584482,33902038]⟩,⟨[fz157,fz36,fz148,fz16,fz2,fz90,fz1,fz139,fz155,fz160,fz215,fz123,fz6,fz232,fz33,fz130,fz238],[2,3641356,153878,15288600,16733574,15900038,40,9995707759,4292241,7345886,(-8584482),5517419,791140,206566,50632712,8584482,33902038]⟩,⟨[fz157,fz36,fz148,fz2,fz90,fz1,fz139,fz58,fz215,fz122,fz222,fz123,fz6,fz232,fz47,fz115,fz49],[12,21848136,923268,56524892,95400228,240,60000000000,40224708,16297184,84101260,91532836,(-17748543),4746840,1239396,(-72833476),16297184,51506892]⟩,⟨[fz157,fz154,fz148,fz16,fz3,fz90,fz5,fz1,fz7,fz155,fz58,fz102,fz215,fz122,fz241,fz242,fz243],[2,791140,153878,1532574,1900,26988263,744137,40,19991415518,10000000000,10343588,5172044,(-5172044),4156575,(-4162366),(-3641356),206566]⟩,⟨[fz157,fz154,fz148,fz16,fz3,fz90,fz5,fz1,fz7,fz155,fz58,fz102,fz215,fz122,fz244,fz245,fz243],[6,2373420,461634,4597722,5700,80964789,2232411,120,59974246554,30000000000,31030764,15516132,(-15516132),12469725,(-8845742),3641356,619698]⟩,⟨[fz157,fz154,fz148,fz16,fz3,fz90,fz5,fz1,fz7,fz155,fz58,fz102,fz215,fz122,fz246,fz247,fz243],[2,791140,153878,1532574,1900,26988263,744137,40,19991415518,10000000000,10343588,5172044,(-5172044),4156575,521010,3641356,206566]⟩]
private theorem fzk6:FQC.allOk 16 fzc6=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem upperF320x66:Rules53 .f 32 ⟨32402856,16200099,-25212982,5805843,6801247,-12606491,-2361413,1178919,1786060,27570969,0,5000000000,-5210257,20,558406,0,99223⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 0 ⟨ζ,h.q.hc,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,un,ut,yn,ezr,erz,t0,l0,y0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 1 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.q.hv.1,h.bi,h.cz,un,ut,yn,ezr,erz,t0,y0,trivial⟩
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 2 ⟨ζ,h.q.hv.1,ez,kwz,tf,d0x0,trivial⟩
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,uk,yn,ez,kz,kwz,y0,d1x0,trivial⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 4 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.cz,av,uk,ay,az,y0,d0x0,d1x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.q.hK,h.bi,h.cz,h.pay.pole.1,ut,yn,y0,d0x0,d1x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ez,y0,d1x0,d3x0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 7 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d5x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 8 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.q.hv.1,h.bi,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d5x0,d6x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 9 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 10 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 11 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.2,h.q.hi,h.bi,h.so,h.cz,h.pay.pole.1,ut,ay,tf,y0,d3x0,d4x1,d4x2,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 14 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,tf,y0,d2x0,d3x0,d3x3,d3x5,ve,trivial⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,yn,y0,d0x0,d1x0,d2x0,d2x1,d3x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 16 ⟨ζ,tf,d2x1,d3x0,ve,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 17 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,y0,d1x0,d2x0,d3x0,d3x5,d4x0,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 0 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 1 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 2 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,av,yn,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 3 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 4 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,hg,ie,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 5 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,yn,cm,hg,ie,ef,her,z0x1,d0x0,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 0 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 1 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,hL,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 2 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 3 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 4 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 5 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,hg,ie,hk,wax0,wax1,wax3,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 6 ⟨ζ,h.q.hc,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,yn,ie,hk,rv,g0x0,wax0,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 6 ⟨ζ,h.q.he.1,h.q.hi,h.q.ha,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hs,rv,lmu,g0x0,y,d0x0,trivial⟩
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 7 ⟨ζ,g0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 7 ⟨ζ,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,ie,hk,rv,lmu,g0x0,y,d0x0,d1x1,trivial⟩
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 8 ⟨ζ,h.q.hv.1,h.b0,h.bi,h.so,h.cz,un,ut,yn,ie,hk,lmu,y,d0x0,d1x0,d1x1,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 9 ⟨ζ,h.q.hi,h.q.hr,h.q.hs,h.bi,h.cz,un,ut,yn,ie,hk,rv,y,d1x0,d1x1,d2x0,d2x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 10 ⟨ζ,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,yn,cm,ie,hk,rv,lmu,y,d0x0,d1x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 8 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 9 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 10 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,yn,hg,ie,la,hw,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ut,av,yn,hg,ie,la,high.eq,wax0,wax1,d0x0,trivial⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 12 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax1,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 13 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,d0x0,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 14 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,yn,hg,ie,la,high.eq,wax0,wax1,wax3,trivial⟩
   ·rcases step53 r (22) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 15 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.cz,un,ut,av,yn,hg,ie,la,high.eq,wax0,wax2,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (11) with d1x0|d1x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 16 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.cz,un,ut,yn,hg,la,high.eq,wax0,wax2,d0x0,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 17 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d1x0,d2x1,d2x3,trivial⟩
     ·rcases step53 w (42) with d2x0|d2x0
      ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 18 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 19 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,ie,g0x0,wax0,wax2,d1x0,d2x0,d3x0,trivial⟩
      ·rcases step53 k (21) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d1x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.bi,h.so,h.cz,un,ut,ay,ie,high.eq,g0x0,wax0,wax2,d2x0,d3x0,trivial⟩
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 22 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,av,yn,ay,ie,lm,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 23 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.1,h.q.ha,h.bi,h.cz,h.pay.pole.1,ut,yn,hg,high.eq,high.w2,wax0,wax1,wax2,d1x0,trivial⟩
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 24 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,yn,high.eq,g0x0,wax0,wax1,wax2,d0x1,d1x0,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 25 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,yn,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d2x0,d2x1,d2x5,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 26 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ay,ie,high.eq,high.w2,high.w5,g0x0,wax0,wax1,wax2,d0x1,trivial⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 27 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 28 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0,trivial⟩
    ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 29 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,d0x1,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 30 ⟨ζ,h.q.hc,h.q.hi,h.bi,h.cz,h.pay.pole.1,ut,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x1,d0x2,d1x0,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQC.f16 fzk1 31 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 0 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,yn,ie,lm,high.eq,high.w2,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 1 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,yn,ie,lm,la,high.eq,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 2 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,yn,ie,lm,la,high.eq,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 3 ⟨ζ,h.q.hL,h.q.he.1,h.q.hi,h.bi,h.cz,un,ut,av,yn,ie,lm,la,high.eq,g0x0,g0x1,y,trivial⟩
theorem upperF321x66:Rules53 .f 32 ⟨8366787,16316806,-25316356,5916181,6742597,-12658178,-2450356,0,1820678,16010237,0,5000000000,-4911539,20,395570,76939,103283⟩:=by
 constructor
 ·intro k r e w a H c b v i p T u z L xT yT h lev hb0 hz cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ez,ezr,erz,kz,kwz,az,ar⟩:=h.noG hz
  change ZeroP45 _ _ _ _ _ at cost
  have cc:4*(k-r+w)≤ -32 ∨ 0≤4*(k-r+w):=by omega
  rcases cost with ⟨t0,l0,x0,y0⟩|⟨t0,y0⟩|⟨t0,y0⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 0 ⟨ζ,h.q.hc,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ue,ezr,erz,t0,l0,x0,y0,trivial⟩
  ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hr,h.b0,h.cz,un,ut,ue,ezr,erz,t0,y0,trivial⟩
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 2 ⟨ζ,h.q.hv.1,ez,kwz,tf,d0x0,trivial⟩
   ·rcases splitMultiple53 hb0 (by decide) (-2) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 3 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,un,ut,ez,kz,kwz,y0,d1x0,trivial⟩
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,uk,y0,d0x0,d1x0,d3x0,d4x0,trivial⟩
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 5 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hK,h.b0,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d2x0,d3x0,d6x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 4 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,ay,ez,y0,d1x0,d3x0,d4x1,d5x0,d6x0,trivial⟩
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 6 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,y0,d0x0,d1x0,d3x0,d6x0,trivial⟩
         ·rcases step53 k (0) with d7x0|d7x0
          ·rcases step53 i (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 7 ⟨ζ,h.q.hv.1,h.b0,h.so,d6x0,d7x0,d8x0,trivial⟩
           ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 8 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.1,h.b0,h.cz,h.pay.pole.1,ut,ez,kz,y0,d0x0,d6x0,d8x0,trivial⟩
          ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 9 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d6x0,d7x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 18 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 19 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.2,h.q.hi,h.b0,h.so,h.cz,h.pay.pole.1,ut,tf,y0,d3x0,d4x1,d4x2,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 10 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,tf,y0,d2x0,d3x0,d3x3,d3x5,ve,trivial⟩
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 11 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,y0,d0x0,d1x0,d2x0,d2x1,d3x0,trivial⟩
      ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d3x0
       rcases splitGap53 h.q.hp (by decide) (4) with d4x0|d4x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 12 ⟨ζ,tf,d2x1,d3x0,ve,d4x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f14 fzk4 13 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,y0,d1x0,d2x0,d3x0,d3x5,d4x0,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 5 ⟨ζ,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,av,cm,hg,ie,z0x1,d0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 23 ⟨ζ,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 6 ⟨ζ,h.q.hL,h.q.hX,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 24 ⟨ζ,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d1x0,trivial⟩
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 25 ⟨ζ,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,cm,hg,ie,z0x0,z0x1,d0x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 7 ⟨ζ,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,av,cm,hg,ie,ef,her,z0x1,d0x0,trivial⟩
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
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 11 ⟨ζ,h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,ie,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 8 ⟨ζ,h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,hg,ie,hk,hL,hX,wax0,wax1,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 12 ⟨ζ,h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 9 ⟨ζ,h.q.hc,h.q.hv.2,h.b0,h.so,h.cz,un,ut,uv,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 13 ⟨ζ,h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.so,h.cz,un,ut,av,hg,ie,hk,wax0,wax1,wax2,wax3,d0x0,trivial⟩
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 10 ⟨ζ,h.q.hc,h.q.he.2,h.q.hv.2,h.b0,h.so,h.cz,un,ut,hg,hk,wax0,wax1,wax2,wax3,d0x0,d1x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 26 ⟨ζ,h.q.hc,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ie,hk,g0x0,wax1,wax2,wax3,d1x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 27 ⟨ζ,h.q.hc,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,hk,rv,g0x0,wax0,wax1,wax2,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 14 ⟨ζ,h.q.hv.2,h.b0,h.so,h.cz,re,un,ut,av,cm,ie,hs,rv,lmu,xmu,g0x0,y,d0x0,trivial⟩
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 28 ⟨ζ,g0x0,d1x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 11 ⟨ζ,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,ie,hk,rv,lmu,xmu,g0x0,y,d0x0,d1x1,trivial⟩
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 12 ⟨ζ,h.q.he.2,h.b0,h.so,h.cz,un,ut,uv,ie,hk,lmu,xmu,y,d0x0,d1x0,d1x1,d2x0,trivial⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 13 ⟨ζ,h.q.he.1,h.q.hi,h.q.hs,h.b0,h.so,h.cz,un,ut,hk,rv,xmu,y,d1x0,d1x1,d2x0,d2x1,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 14 ⟨ζ,h.q.hi,h.b0,h.so,h.cz,un,ut,uv,cm,ie,hk,rv,lmu,xmu,y,d0x0,d1x1,trivial⟩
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
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 15 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 16 ⟨ζ,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,hw,high.eq,wax0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 17 ⟨ζ,h.q.hc,h.q.hX,h.q.hv.2,h.q.ha,h.b0,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (13) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 18 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 r (28) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 19 ⟨ζ,h.q.hv.1,h.q.ha,h.b0,h.so,hg,ie,high.eq,wax0,d0x0,d2x0,trivial⟩
      ·rcases splitGap53 h.q.hp (by decide) (14) with d3x0|d3x0
       ·rcases step53 i (0) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 20 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,un,ut,hg,la,high.eq,wax0,wax1,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·rcases h.highCash64 high with ⟨d5x0,d5x1⟩|d5x0|⟨d5x0,d5x1,d5x2,d5x3⟩|⟨d5x0,d5x1,d5x2,d5x3⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 21 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hv.2,h.b0,h.so,h.cz,av,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 22 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.b0,h.cz,un,ut,high.eq,g0x0,wax0,wax1,d1x0,d2x0,d3x0,d4x0,d5x0,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 23 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.b0,h.so,hg,high.eq,wax0,d3x0,d5x1,trivial⟩
         ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 24 ⟨ζ,h.q.he.2,h.q.hv.1,h.b0,h.so,hg,high.eq,wax0,d3x0,d5x2,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 29 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,g0x0,wax0,wax1,d1x0,d3x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (14) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 25 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 26 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 27 ⟨ζ,h.q.hc,h.q.hv.2,h.q.ha,h.b0,h.cz,un,ut,av,hg,ie,la,high.eq,wax0,wax1,wax2,wax3,trivial⟩
   ·rcases splitGap53 h.q.hp (by decide) (10) with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 28 ⟨ζ,h.q.he.2,h.q.hv.1,h.q.hv.2,h.q.ha,h.b0,h.so,hg,high.eq,wax0,d0x0,trivial⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases step53 k (20) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 30 ⟨ζ,h.q.hc,h.q.hL,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,g0x0,wax0,wax1,wax2,d0x0,d2x0,trivial⟩
      ·rcases step53 r (22) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 29 ⟨ζ,h.q.ha,hg,high.eq,wax0,d2x0,d3x0,trivial⟩
       ·rcases splitGap53 h.q.hp (by decide) (11) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk0 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,un,ut,g0x0,wax0,wax1,wax2,d1x0,d2x0,d3x0,d4x0,trivial⟩
        ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk5 0 ⟨ζ,h.q.hc,h.q.hL,h.q.he.1,h.q.hi,h.b0,h.so,h.cz,un,ut,g0x0,wax0,wax1,wax2,d1x0,d4x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 30 ⟨ζ,h.q.he.2,hg,high.eq,wax0,d1x1,d1x3,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk3 31 ⟨ζ,h.q.hc,h.q.hL,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,g0x0,wax0,wax1,wax2,d1x0,d1x1,d1x5,d2x0,trivial⟩
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 0 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.b0,h.cz,un,av,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 1 ⟨ζ,h.q.hc,h.q.hX,h.q.ha,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d1x2,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 2 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0,trivial⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 3 ⟨ζ,h.q.he.2,h.q.ha,hg,lm,d0x0,d1x1,d2x0,trivial⟩
      ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 4 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d1x1,d2x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 15 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0,trivial⟩
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 16 ⟨ζ,h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 5 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x1,d3x0,trivial⟩
     ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 17 ⟨ζ,h.q.hv.1,ay,ie,lm,high.eq,d1x1,d2x0,trivial⟩
      ·rcases step53 k (26) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQC.f17 fzk2 18 ⟨ζ,h.q.hc,h.q.hX,h.b0,h.cz,h.pay.pole.1,ut,ya,ie,lm,high.eq,g0x0,wax0,wax1,wax2,d0x0,d2x0,d3x0,trivial⟩
       ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 6 ⟨ζ,h.q.hc,h.q.hX,h.q.he.1,h.q.hi,h.b0,h.cz,h.pay.pole.1,ut,hg,high.eq,wax0,wax1,wax2,d0x0,d1x1,d3x0,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 7 ⟨ζ,h.q.hc,h.q.hX,h.q.hi,h.b0,h.cz,h.pay.pole.1,ie,high.eq,high.w2,g0x0,wax0,wax1,wax2,d0x0,d0x1,d0x5,trivial⟩
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQC.f15 fzk5 1 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax0,y7,trivial⟩
    ·exact Int.not_lt.mp fun ζ=>FQC.f15 fzk5 2 ⟨ζ,h.q.hc,h.q.hL,h.q.hX,h.q.hi,h.b0,h.cz,un,ut,uv,ie,high.w2,high.w5,g0x0,wax1,ge8,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 8 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 9 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQC.f16 fzk6 10 ⟨ζ,h.q.hL,h.q.hX,h.q.he.1,h.q.hv.1,h.b0,h.so,h.cz,un,ut,ie,la,high.eq,high.w2,g0x0,g0x1,y,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
