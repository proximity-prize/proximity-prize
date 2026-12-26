import Mathlib.Tactic
import ProximityPrize.SubmissionBinaryLower.FarkasCheck
namespace ProximityPrize.SubmissionBinaryLower
private noncomputable def fz0:FQC.R:=.le (.add (.sub (.sub (.add (.add (.sub (.mul 3 (.v 0)) (.mul 2 (.v 1))) (.v 2)) (.mul 2 (.v 3))) (.v 4)) (.mul 2 (.v 5))) (.mul 11 (.v 6))) (.neg (.k 1))
private noncomputable def fz1:FQC.R:=.le (.k 0) (.v 7)
private noncomputable def fz2:FQC.R:=.le (.k 0) (.add (.neg (.v 6)) (.v 8))
private noncomputable def fz3:FQC.R:=.le (.k 0) (.sub (.k 1) (.v 8))
private noncomputable def fz4:FQC.R:=.le (.k 0) (.sub (.add (.k 1) (.mul 2 (.v 3))) (.v 4))
private noncomputable def fz5:FQC.R:=.le (.k 0) (.add (.add (.sub (.neg (.v 2)) (.mul 2 (.v 3))) (.mul 3 (.v 4))) (.v 6))
private noncomputable def fz6:FQC.R:=.le (.k 0) (.sub (.v 2) (.v 5))
private noncomputable def fz7:FQC.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 9))) (.v 4))
private noncomputable def fz8:FQC.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 9))) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 5)) (.mul 50 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fz9:FQC.R:=.le (.k 0) (.sub (.neg (.k 1)) (.v 3))
private noncomputable def fz10:FQC.R:=.le (.k 0) (.v 6)
private noncomputable def fz11:FQC.R:=.le (.k 0) (.sub (.k 1) (.v 5))
private noncomputable def fz12:FQC.R:=.le (.k 0) (.sub (.add (.neg (.v 1)) (.mul 2 (.v 8))) (.v 4))
private noncomputable def fz13:FQC.R:=.le (.k 0) (.add (.sub (.add (.neg (.v 3)) (.v 4)) (.v 5)) (.v 6))
private noncomputable def fz14:FQC.R:=.le (.k 0) (.sub (.add (.sub (.add (.add (.add (.sub (.mul 15 (.v 0)) (.mul 20 (.v 8))) (.mul 3 (.v 2))) (.mul 6 (.v 3))) (.mul 2 (.v 4))) (.v 5)) (.mul 50 (.v 6))) (.mul 2 (.v 7)))
private noncomputable def fz15:FQC.R:=.le (.k 0) (.v 3)
private noncomputable def fz16:FQC.R:=.le (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 0)) (.mul 2 (.v 1))) (.mul 7 (.v 8))) (.mul 3 (.v 2))) (.mul 5 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 9))) (.mul 33 (.v 5))) (.mul 4 (.v 6))) (.mul 2 (.v 10))) (.v 11)) (.v 12)) (.mul 2 (.v 13))) (.neg (.k 1))
private noncomputable def fz17:FQC.R:=.le (.v 5) (.v 7)
private noncomputable def fz18:FQC.R:=.le (.v 9) (.k 1)
private noncomputable def fz19:FQC.R:=.ge (.v 0) (.sub (.v 14) (.mul 2 (.v 5)))
private noncomputable def fz20:FQC.R:=.le (.v 1) (.sub (.mul 2 (.v 8)) (.v 4))
private noncomputable def fz21:FQC.R:=.ge (.v 10) (.k 0)
private noncomputable def fz22:FQC.R:=.ge (.mul 4 (.v 12)) (.add (.sub (.neg (.v 15)) (.k 1)) (.v 7))
private noncomputable def fz23:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 8))) (.mul 5 (.v 2))) (.mul 10 (.v 3))) (.mul 3 (.v 4))) (.mul 3 (.v 9))) (.mul 56 (.v 5))) (.mul 8 (.v 6))) (.v 10)) (.mul 2 (.v 12))) (.mul 4 (.v 13))) (.k 0)
private noncomputable def fz24:FQC.R:=.eq (.v 11) (.sub (.add (.v 12) (.v 16)) (.k 4))
private noncomputable def fz25:FQC.R:=.le (.v 15) (.add (.add (.mul 2 (.v 14)) (.v 2)) (.mul 3 (.v 5)))
private noncomputable def fz26:FQC.R:=.eq (.v 5) (.k 0)
private noncomputable def fz27:FQC.R:=.eq (.v 6) (.k 0)
private noncomputable def fz28:FQC.R:=.ge (.add (.v 0) (.mul 2 (.v 5))) (.k 4)
private noncomputable def fz29:FQC.R:=.le (.sub (.v 11) (.mul 2 (.v 16))) (.neg (.k 8))
private noncomputable def fz30:FQC.R:=.ge (.mul 4 (.v 12)) (.sub (.sub (.neg (.v 14)) (.mul 2 (.v 5))) (.mul 2 (.v 2)))
private noncomputable def fz31:FQC.R:=.le (.v 15) (.sub (.add (.mul 4 (.v 14)) (.mul 4 (.v 5))) (.v 7))
private noncomputable def fz32:FQC.R:=.eq (.v 5) (.k 1)
private noncomputable def fz33:FQC.R:=.eq (.v 6) (.k 1)
private noncomputable def fz34:FQC.R:=.eq (.add (.v 0) (.mul 2 (.v 5))) (.k 2)
private noncomputable def fz35:FQC.R:=.eq (.v 4) (.add (.mul 2 (.v 3)) (.v 17))
private noncomputable def fz36:FQC.R:=.ge (.v 13) (.k 0)
private noncomputable def fz37:FQC.R:=.le (.v 17) (.k 1)
private noncomputable def fz38:FQC.R:=.ge (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 0)) (.v 1)) (.mul 10 (.v 8))) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.v 4)) (.mul 3 (.v 9))) (.mul 31 (.v 5))) (.mul 3 (.v 13))) (.k 0)
private noncomputable def fz39:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 8))) (.mul 5 (.v 2))) (.mul 7 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 9))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 10)) (.mul 3 (.v 12))) (.v 13)) (.k 0)
private noncomputable def fz40:FQC.R:=.eq (.add (.v 0) (.mul 2 (.v 5))) (.k 0)
private noncomputable def fz41:FQC.R:=.le (.v 8) (.k 0)
private noncomputable def fz42:FQC.R:=.le (.mul 4 (.v 8)) (.sub (.add (.v 15) (.k 1)) (.v 17))
private noncomputable def fz43:FQC.R:=.ge (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 0)) (.mul 12 (.v 8))) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 9))) (.mul 30 (.v 5))) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fz44:FQC.R:=.ge (.v 8) (.k 1)
private noncomputable def fz45:FQC.R:=.le (.add (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 10 (.v 0)) (.mul 2 (.v 1))) (.mul 7 (.v 7))) (.mul 3 (.v 2))) (.mul 5 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 8))) (.mul 33 (.v 5))) (.mul 4 (.v 6))) (.mul 2 (.v 9))) (.v 10)) (.v 11)) (.mul 2 (.v 12))) (.neg (.k 1))
private noncomputable def fz46:FQC.R:=.eq (.v 4) (.add (.mul 2 (.v 3)) (.v 14))
private noncomputable def fz47:FQC.R:=.ge (.v 12) (.k 0)
private noncomputable def fz48:FQC.R:=.le (.v 14) (.k 1)
private noncomputable def fz49:FQC.R:=.ge (.v 2) (.k 0)
private noncomputable def fz50:FQC.R:=.le (.v 8) (.add (.add (.v 3) (.v 14)) (.v 5))
private noncomputable def fz51:FQC.R:=.le (.v 1) (.sub (.mul 2 (.v 7)) (.v 4))
private noncomputable def fz52:FQC.R:=.ge (.v 9) (.k 0)
private noncomputable def fz53:FQC.R:=.ge (.add (.add (.v 13) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def fz54:FQC.R:=.ge (.add (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 9 (.v 0)) (.v 1)) (.mul 10 (.v 7))) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.v 4)) (.mul 3 (.v 8))) (.mul 31 (.v 5))) (.mul 3 (.v 12))) (.k 0)
private noncomputable def fz55:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 7))) (.mul 5 (.v 2))) (.mul 10 (.v 3))) (.mul 3 (.v 4))) (.mul 3 (.v 8))) (.mul 56 (.v 5))) (.mul 8 (.v 6))) (.v 9)) (.mul 2 (.v 11))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fz56:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 7))) (.mul 5 (.v 2))) (.mul 7 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 8))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 9)) (.mul 3 (.v 11))) (.v 12)) (.k 0)
private noncomputable def fz57:FQC.R:=.le (.v 7) (.k 0)
private noncomputable def fz58:FQC.R:=.ge (.sub (.v 10) (.mul 2 (.v 13))) (.k 0)
private noncomputable def fz59:FQC.R:=.eq (.v 4) (.add (.mul 2 (.v 3)) (.v 15))
private noncomputable def fz60:FQC.R:=.le (.v 15) (.k 1)
private noncomputable def fz61:FQC.R:=.le (.v 8) (.k 1)
private noncomputable def fz62:FQC.R:=.le (.v 8) (.add (.add (.v 3) (.v 15)) (.v 5))
private noncomputable def fz63:FQC.R:=.ge (.v 0) (.sub (.v 13) (.mul 2 (.v 5)))
private noncomputable def fz64:FQC.R:=.ge (.mul 4 (.v 11)) (.sub (.sub (.neg (.v 13)) (.mul 2 (.v 5))) (.mul 2 (.v 2)))
private noncomputable def fz65:FQC.R:=.ge (.add (.add (.v 14) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def fz66:FQC.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 14)) (.k 4))
private noncomputable def fz67:FQC.R:=.le (.v 7) (.sub (.neg (.v 9)) (.v 11))
private noncomputable def fz68:FQC.R:=.ge (.sub (.v 10) (.mul 2 (.v 14))) (.k 0)
private noncomputable def fz69:FQC.R:=.eq (.v 4) (.add (.mul 2 (.v 3)) (.v 16))
private noncomputable def fz70:FQC.R:=.le (.v 16) (.k 1)
private noncomputable def fz71:FQC.R:=.ge (.add (.add (.v 15) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def fz72:FQC.R:=.ge (.mul 4 (.v 15)) (.sub (.neg (.v 14)) (.k 1))
private noncomputable def fz73:FQC.R:=.le (.v 14) (.add (.add (.mul 2 (.v 13)) (.v 2)) (.mul 3 (.v 5)))
private noncomputable def fz74:FQC.R:=.ge (.sub (.v 10) (.mul 2 (.v 15))) (.k 0)
private noncomputable def fz75:FQC.R:=.ge (.mul 2 (.add (.v 4) (.mul 2 (.v 18)))) (.v 14)
private noncomputable def fz76:FQC.R:=.ge (.add (.add (.v 16) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def fz77:FQC.R:=.ge (.mul 4 (.v 16)) (.sub (.neg (.v 15)) (.k 1))
private noncomputable def fz78:FQC.R:=.le (.v 8) (.sub (.neg (.v 18)) (.v 16))
private noncomputable def fz79:FQC.R:=.le (.sub (.sub (.add (.sub (.v 4) (.v 1)) (.mul 2 (.v 10))) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.neg (.k 8))
private noncomputable def fz80:FQC.R:=.le (.sub (.v 11) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fz81:FQC.R:=.ge (.sub (.v 11) (.mul 2 (.v 16))) (.k 0)
private noncomputable def fz82:FQC.R:=.le (.v 7) (.sub (.neg (.v 16)) (.v 14))
private noncomputable def fz83:FQC.R:=.ge (.mul 2 (.v 11)) (.sub (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 2)))
private noncomputable def fz84:FQC.R:=.ge (.sub (.sub (.add (.sub (.v 4) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fz85:FQC.R:=.le (.v 9) (.v 2)
private noncomputable def fz86:FQC.R:=.ge (.mul 4 (.v 12)) (.sub (.add (.sub (.sub (.mul 2 (.v 17)) (.mul 8 (.v 18))) (.mul 2 (.v 2))) (.v 14)) (.k 2))
private noncomputable def fz87:FQC.R:=.le (.v 3) (.k 2)
private noncomputable def fz88:FQC.R:=.le (.v 10) (.k 0)
private noncomputable def fz89:FQC.R:=.le (.sub (.sub (.sub (.add (.v 4) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fz90:FQC.R:=.ge (.sub (.sub (.add (.sub (.v 4) (.v 1)) (.mul 2 (.v 10))) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.k 0)
private noncomputable def fz91:FQC.R:=.ge (.v 10) (.k 1)
private noncomputable def fz92:FQC.R:=.ge (.v 17) (.k 0)
private noncomputable def fz93:FQC.R:=.ge (.v 3) (.k 3)
private noncomputable def fz94:FQC.R:=.ge (.sub (.sub (.sub (.add (.v 4) (.mul 2 (.v 18))) (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 12))) (.k 8)
private noncomputable def fz95:FQC.R:=.ge (.add (.add (.sub (.add (.add (.sub (.mul 9 (.v 0)) (.mul 12 (.v 7))) (.mul 2 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 8))) (.mul 30 (.v 5))) (.mul 2 (.v 12))) (.k 0)
private noncomputable def fz96:FQC.R:=.eq (.v 10) (.sub (.add (.v 11) (.v 13)) (.k 4))
private noncomputable def fz97:FQC.R:=.le (.sub (.sub (.add (.sub (.v 4) (.v 1)) (.mul 2 (.v 9))) (.mul 2 (.v 2))) (.mul 4 (.v 11))) (.neg (.k 8))
private noncomputable def fz98:FQC.R:=.le (.v 8) (.v 2)
private noncomputable def fz99:FQC.R:=.eq (.v 10) (.add (.v 11) (.v 14))
private noncomputable def fz100:FQC.R:=.ge (.sub (.v 10) (.mul 2 (.v 14))) (.k 8)
private noncomputable def fz101:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 24 (.v 5))) (.mul 8 (.v 6))) (.v 9)) (.neg (.k 1))
private noncomputable def fz102:FQC.R:=.eq (.v 4) (.add (.mul 2 (.v 3)) (.v 12))
private noncomputable def fz103:FQC.R:=.le (.add (.v 10) (.v 5)) (.k 1)
private noncomputable def fz104:FQC.R:=.le (.v 8) (.add (.add (.v 3) (.v 12)) (.v 5))
private noncomputable def fz105:FQC.R:=.ge (.sub (.add (.mul 2 (.v 4)) (.v 12)) (.v 2)) (.neg (.v 5))
private noncomputable def fz106:FQC.R:=.ge (.mul 4 (.v 9)) (.sub (.sub (.neg (.v 11)) (.mul 2 (.v 5))) (.mul 2 (.v 2)))
private noncomputable def fz107:FQC.R:=.ge (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 10 (.v 0)) (.mul 13 (.v 7))) (.mul 3 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 8))) (.mul 33 (.v 5))) (.mul 4 (.v 6))) (.v 9)) (.v 10)) (.k 0)
private noncomputable def fz108:FQC.R:=.eq (.v 11) (.k 0)
private noncomputable def fz109:FQC.R:=.eq (.v 0) (.mul (-2) (.v 5))
private noncomputable def fz110:FQC.R:=.le (.sub (.v 2) (.v 8)) (.k 2)
private noncomputable def fz111:FQC.R:=.ge (.sub (.v 2) (.v 8)) (.k 4)
private noncomputable def fz112:FQC.R:=.ge (.v 0) (.sub (.k 2) (.mul 2 (.v 5)))
private noncomputable def fz113:FQC.R:=.ge (.v 0) (.add (.sub (.v 11) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fz114:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 6))) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.mul 24 (.v 3))) (.mul 8 (.v 4))) (.v 8)) (.neg (.k 1))
private noncomputable def fz115:FQC.R:=.le (.v 3) (.v 5)
private noncomputable def fz116:FQC.R:=.eq (.v 3) (.k 1)
private noncomputable def fz117:FQC.R:=.eq (.v 4) (.k 1)
private noncomputable def fz118:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 6))) (.mul 2 (.v 2))) (.mul 2 (.v 7))) (.mul 24 (.v 4))) (.mul 8 (.v 5))) (.v 8)) (.neg (.k 1))
private noncomputable def fz119:FQC.R:=.le (.v 7) (.v 2)
private noncomputable def fz120:FQC.R:=.ge (.sub (.add (.mul 2 (.v 3)) (.v 10)) (.v 2)) (.neg (.v 4))
private noncomputable def fz121:FQC.R:=.le (.v 1) (.sub (.mul 2 (.v 6)) (.v 3))
private noncomputable def fz122:FQC.R:=.ge (.mul 4 (.v 8)) (.sub (.sub (.neg (.v 9)) (.mul 2 (.v 4))) (.mul 2 (.v 2)))
private noncomputable def fz123:FQC.R:=.le (.v 6) (.k 0)
private noncomputable def fz124:FQC.R:=.eq (.v 9) (.k 0)
private noncomputable def fz125:FQC.R:=.eq (.v 0) (.mul (-2) (.v 4))
private noncomputable def fz126:FQC.R:=.eq (.v 10) (.k 0)
private noncomputable def fz127:FQC.R:=.eq (.v 7) (.k 1)
private noncomputable def fz128:FQC.R:=.ge (.v 0) (.add (.sub (.v 9) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fz129:FQC.R:=.ge (.v 11) (.k 1)
private noncomputable def fz130:FQC.R:=.eq (.v 10) (.k 1)
private noncomputable def fz131:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 24 (.v 5))) (.mul 8 (.v 6))) (.v 11)) (.neg (.k 1))
private noncomputable def fz132:FQC.R:=.le (.add (.v 12) (.v 5)) (.k 1)
private noncomputable def fz133:FQC.R:=.ge (.sub (.add (.mul 2 (.v 4)) (.v 15)) (.v 2)) (.neg (.v 5))
private noncomputable def fz134:FQC.R:=.ge (.mul 4 (.v 11)) (.add (.sub (.neg (.v 14)) (.k 1)) (.v 7))
private noncomputable def fz135:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 8))) (.mul 5 (.v 2))) (.mul 7 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 9))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 10)) (.mul 3 (.v 11))) (.v 12)) (.k 0)
private noncomputable def fz136:FQC.R:=.le (.v 8) (.sub (.neg (.v 10)) (.v 11))
private noncomputable def fz137:FQC.R:=.eq (.v 13) (.k 0)
private noncomputable def fz138:FQC.R:=.le (.sub (.v 1) (.v 15)) (.k 0)
private noncomputable def fz139:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 24 (.v 5))) (.mul 8 (.v 6))) (.v 10)) (.neg (.k 1))
private noncomputable def fz140:FQC.R:=.le (.add (.v 11) (.v 5)) (.k 1)
private noncomputable def fz141:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 17 (.v 0)) (.v 1)) (.mul 20 (.v 7))) (.mul 5 (.v 2))) (.mul 10 (.v 3))) (.mul 3 (.v 4))) (.mul 3 (.v 8))) (.mul 56 (.v 5))) (.mul 8 (.v 6))) (.v 9)) (.mul 2 (.v 10))) (.mul 4 (.v 11))) (.k 0)
private noncomputable def fz142:FQC.R:=.le (.v 7) (.sub (.neg (.v 9)) (.v 10))
private noncomputable def fz143:FQC.R:=.eq (.v 8) (.k 1)
private noncomputable def fz144:FQC.R:=.ge (.sub (.v 1) (.v 12)) (.k 2)
private noncomputable def fz145:FQC.R:=.le (.v 14) (.sub (.add (.mul 4 (.v 13)) (.mul 4 (.v 5))) (.v 7))
private noncomputable def fz146:FQC.R:=.eq (.v 4) (.add (.mul 2 (.v 3)) (.v 13))
private noncomputable def fz147:FQC.R:=.ge (.mul 4 (.v 10)) (.sub (.sub (.neg (.v 12)) (.mul 2 (.v 5))) (.mul 2 (.v 2)))
private noncomputable def fz148:FQC.R:=.ge (.add (.add (.add (.sub (.add (.sub (.sub (.add (.add (.sub (.sub (.mul 12 (.v 0)) (.v 1)) (.mul 13 (.v 7))) (.mul 5 (.v 2))) (.mul 7 (.v 3))) (.mul 3 (.v 4))) (.mul 2 (.v 8))) (.mul 39 (.v 5))) (.mul 12 (.v 6))) (.v 9)) (.mul 3 (.v 10))) (.v 11)) (.k 0)
private noncomputable def fz149:FQC.R:=.ge (.v 0) (.add (.sub (.v 12) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fz150:FQC.R:=.le (.sub (.v 1) (.v 13)) (.k 0)
private noncomputable def fz151:FQC.R:=.ge (.sub (.add (.mul 2 (.v 3)) (.v 9)) (.v 2)) (.neg (.v 4))
private noncomputable def fz152:FQC.R:=.le (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 10))) (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 8))) (.k 0)
private noncomputable def fz153:FQC.R:=.le (.v 7) (.k 1)
private noncomputable def fz154:FQC.R:=.le (.v 6) (.sub (.neg (.v 11)) (.v 9))
private noncomputable def fz155:FQC.R:=.eq (.v 1) (.sub (.mul 2 (.v 6)) (.v 3))
private noncomputable def fz156:FQC.R:=.le (.sub (.v 1) (.v 10)) (.k 0)
private noncomputable def fz157:FQC.R:=.le (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 11))) (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 8))) (.k 0)
private noncomputable def fz158:FQC.R:=.le (.sub (.v 8) (.v 9)) (.k 0)
private noncomputable def fz159:FQC.R:=.ge (.add (.add (.v 11) (.v 0)) (.mul 3 (.v 5))) (.k 0)
private noncomputable def fz160:FQC.R:=.le (.v 7) (.sub (.neg (.v 13)) (.v 11))
private noncomputable def fz161:FQC.R:=.eq (.v 12) (.k 0)
private noncomputable def fz162:FQC.R:=.le (.sub (.v 9) (.v 11)) (.k 0)
private noncomputable def fz163:FQC.R:=.ge (.add (.add (.v 9) (.v 0)) (.mul 3 (.v 4))) (.k 0)
private noncomputable def fz164:FQC.R:=.ge (.sub (.v 8) (.v 9)) (.k 8)
private noncomputable def fz165:FQC.R:=.ge (.add (.add (.v 10) (.v 0)) (.mul 3 (.v 4))) (.k 0)
private noncomputable def fz166:FQC.R:=.le (.v 6) (.sub (.neg (.v 12)) (.v 10))
private noncomputable def fz167:FQC.R:=.ge (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 12))) (.v 1)) (.mul 2 (.v 2))) (.mul 4 (.v 8))) (.k 8)
private noncomputable def fz168:FQC.R:=.ge (.sub (.add (.mul 2 (.v 3)) (.v 11)) (.v 2)) (.neg (.v 4))
private noncomputable def fz169:FQC.R:=.ge (.v 12) (.k 1)
private noncomputable def fz170:FQC.R:=.eq (.v 11) (.k 1)
private noncomputable def fz171:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 5))) (.mul 2 (.v 2))) (.mul 2 (.v 6))) (.mul 24 (.v 3))) (.mul 8 (.v 4))) (.v 7)) (.neg (.k 1))
private noncomputable def fz172:FQC.R:=.eq (.v 0) (.mul (-2) (.v 3))
private noncomputable def fz173:FQC.R:=.eq (.v 0) (.k 0)
private noncomputable def fz174:FQC.R:=.ge (.v 0) (.k 4)
private noncomputable def fz175:FQC.R:=.ge (.v 15) (.k 0)
private noncomputable def fz176:FQC.R:=.ge (.v 0) (.add (.sub (.v 13) (.mul 2 (.v 5))) (.v 6))
private noncomputable def fz177:FQC.R:=.ge (.sub (.add (.mul 2 (.v 3)) (.v 12)) (.v 2)) (.neg (.v 4))
private noncomputable def fz178:FQC.R:=.ge (.mul 4 (.v 11)) (.sub (.neg (.v 10)) (.k 1))
private noncomputable def fz179:FQC.R:=.le (.v 10) (.add (.add (.mul 2 (.v 9)) (.v 2)) (.mul 3 (.v 4)))
private noncomputable def fz180:FQC.R:=.le (.v 6) (.sub (.neg (.v 13)) (.v 11))
private noncomputable def fz181:FQC.R:=.ge (.v 0) (.sub (.k 2) (.mul 2 (.v 4)))
private noncomputable def fz182:FQC.R:=.ge (.mul 2 (.add (.v 3) (.mul 2 (.v 13)))) (.mul 3 (.v 9))
private noncomputable def fz183:FQC.R:=.eq (.mul 2 (.v 8)) (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 13))) (.v 9)) (.v 4)) (.v 2))
private noncomputable def fz184:FQC.R:=.ge (.v 13) (.k 1)
private noncomputable def fz185:FQC.R:=.eq (.v 12) (.k 1)
private noncomputable def fz186:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 8))) (.mul 2 (.v 2))) (.mul 2 (.v 9))) (.mul 24 (.v 5))) (.mul 8 (.v 6))) (.v 10)) (.neg (.k 1))
private noncomputable def fz187:FQC.R:=.ge (.mul 4 (.v 10)) (.add (.sub (.neg (.v 13)) (.k 1)) (.v 7))
private noncomputable def fz188:FQC.R:=.ge (.add (.add (.sub (.add (.sub (.add (.add (.sub (.mul 10 (.v 0)) (.mul 13 (.v 8))) (.mul 3 (.v 2))) (.mul 4 (.v 3))) (.mul 2 (.v 9))) (.mul 33 (.v 5))) (.mul 4 (.v 6))) (.v 10)) (.v 11)) (.k 0)
private noncomputable def fz189:FQC.R:=.le (.v 13) (.sub (.add (.mul 4 (.v 12)) (.mul 4 (.v 5))) (.v 7))
private noncomputable def fz190:FQC.R:=.le (.v 8) (.sub (.neg (.v 16)) (.v 14))
private noncomputable def fz191:FQC.R:=.ge (.mul 2 (.v 10)) (.sub (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 15))) (.mul 2 (.v 16))) (.mul 2 (.v 2)))
private noncomputable def fz192:FQC.R:=.ge (.mul 2 (.add (.v 4) (.mul 2 (.v 16)))) (.mul 3 (.v 12))
private noncomputable def fz193:FQC.R:=.le (.sub (.v 10) (.v 14)) (.k 0)
private noncomputable def fz194:FQC.R:=.le (.add (.sub (.add (.sub (.add (.sub (.sub (.mul 7 (.v 0)) (.mul 2 (.v 1))) (.mul 5 (.v 7))) (.mul 2 (.v 2))) (.mul 2 (.v 8))) (.mul 24 (.v 4))) (.mul 8 (.v 5))) (.v 9)) (.neg (.k 1))
private noncomputable def fz195:FQC.R:=.le (.v 4) (.v 6)
private noncomputable def fz196:FQC.R:=.le (.v 1) (.sub (.mul 2 (.v 7)) (.v 3))
private noncomputable def fz197:FQC.R:=.ge (.mul 4 (.v 9)) (.add (.sub (.neg (.v 11)) (.k 1)) (.v 6))
private noncomputable def fz198:FQC.R:=.le (.v 11) (.sub (.add (.mul 4 (.v 10)) (.mul 4 (.v 4))) (.v 6))
private noncomputable def fz199:FQC.R:=.le (.v 7) (.sub (.neg (.v 14)) (.v 12))
private noncomputable def fz200:FQC.R:=.ge (.mul 4 (.v 9)) (.sub (.add (.sub (.sub (.mul 2 (.v 13)) (.mul 8 (.v 14))) (.mul 2 (.v 2))) (.v 10)) (.k 2))
private noncomputable def fz201:FQC.R:=.ge (.mul 2 (.add (.v 3) (.mul 2 (.v 14)))) (.mul 3 (.v 10))
private noncomputable def fz202:FQC.R:=.le (.sub (.v 9) (.v 12)) (.k 0)
private noncomputable def fz203:FQC.R:=.ge (.v 0) (.add (.sub (.v 10) (.mul 2 (.v 4))) (.v 5))
private noncomputable def fz204:FQC.R:=.ge (.mul 4 (.v 14)) (.sub (.neg (.v 13)) (.k 1))
private noncomputable def fz205:FQC.R:=.ge (.sub (.v 10) (.v 14)) (.k 8)
private noncomputable def fz206:FQC.R:=.ge (.mul 4 (.v 9)) (.sub (.sub (.neg (.v 10)) (.mul 2 (.v 4))) (.mul 2 (.v 2)))
private noncomputable def fz207:FQC.R:=.ge (.mul 4 (.v 12)) (.sub (.neg (.v 11)) (.k 1))
private noncomputable def fz208:FQC.R:=.eq (.v 14) (.k 0)
private noncomputable def fz209:FQC.R:=.eq (.mul 2 (.v 9)) (.sub (.sub (.sub (.add (.v 3) (.mul 2 (.v 14))) (.v 10)) (.v 4)) (.v 2))
private noncomputable def fz210:FQC.R:=.ge (.v 14) (.k 0)
private noncomputable def fz211:FQC.R:=.ge (.mul 4 (.v 10)) (.sub (.sub (.neg (.v 11)) (.mul 2 (.v 5))) (.mul 2 (.v 2)))
private noncomputable def fz212:FQC.R:=.ge (.mul 4 (.v 13)) (.sub (.neg (.v 12)) (.k 1))
private noncomputable def fz213:FQC.R:=.le (.v 12) (.sub (.add (.mul 4 (.v 11)) (.mul 4 (.v 5))) (.v 7))
private noncomputable def fz214:FQC.R:=.le (.v 8) (.sub (.neg (.v 15)) (.v 13))
private noncomputable def fz215:FQC.R:=.ge (.mul 2 (.v 10)) (.sub (.sub (.add (.mul 2 (.v 3)) (.mul 2 (.v 14))) (.mul 2 (.v 15))) (.mul 2 (.v 2)))
private noncomputable def fz216:FQC.R:=.eq (.v 15) (.k 0)
private noncomputable def fz217:FQC.R:=.eq (.mul 2 (.v 10)) (.sub (.sub (.sub (.add (.v 4) (.mul 2 (.v 15))) (.v 11)) (.v 5)) (.v 2))
private noncomputable def fz218:FQC.R:=.ge (.v 14) (.k 1)
private noncomputable def fz219:FQC.R:=.eq (.v 13) (.k 1)
private noncomputable def fz220:FQC.R:=.ge (.v 15) (.k 1)
private noncomputable def fz221:FQC.R:=.eq (.v 14) (.k 1)
@[reducible] private noncomputable def fzc0:List FQC.C:=[⟨[fz0,fz1,fz2,fz3,fz4,fz5,fz6,fz7,fz8,fz9],[5,2,2,2,18,7,9,10,1,18]⟩]
private theorem fzk0:FQC.allOk 10 fzc0=true:=by decide +kernel
@[reducible] private noncomputable def fzc1:List FQC.C:=[⟨[fz0,fz10,fz1,fz11,fz6,fz12,fz13,fz14,fz15],[5,2,2,4,2,10,3,1,7]⟩,⟨[fz114,fz115,fz116,fz117,fz26],[0,1,(-1),0,1]⟩,⟨[fz114,fz115,fz116,fz117,fz26],[0,1,(-1),0,1]⟩,⟨[fz114,fz115,fz116,fz117,fz26],[0,1,(-1),0,1]⟩,⟨[fz114,fz115,fz116,fz117,fz26],[0,1,(-1),0,1]⟩]
private theorem fzk1:FQC.allOk 9 fzc1=true:=by decide +kernel
@[reducible] private noncomputable def fzc2:List FQC.C:=[⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz26,fz27,fz28,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,1,2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz26,fz27,fz28,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,1,4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz32,fz27,fz28,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,1,2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz32,fz27,fz28,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,1,4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz32,fz33,fz28,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,1,2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz32,fz33,fz28,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,1,4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz26,fz27,fz34,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz26,fz27,fz34,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz32,fz27,fz34,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz32,fz27,fz34,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz32,fz33,fz34,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz32,fz33,fz34,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz32,fz27,fz40,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz32,fz27,fz40,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz22,fz23,fz24,fz25,fz32,fz33,fz40,fz29],[2,1,1,2,3,3,1,1,(-4),1,(-2),0,(-1),2]⟩,⟨[fz16,fz17,fz18,fz19,fz20,fz21,fz30,fz22,fz23,fz24,fz31,fz32,fz33,fz40,fz29],[4,2,2,5,6,6,1,1,2,(-8),1,(-4),0,(-1),4]⟩,⟨[fz45,fz69,fz47,fz70,fz49,fz61,fz63,fz51,fz52,fz71,fz72,fz54,fz55,fz56,fz73,fz74],[12,2,1,2,2,2,6,16,19,12,3,3,3,2,3,12]⟩,⟨[fz45,fz59,fz47,fz61,fz63,fz51,fz64,fz65,fz54,fz82,fz83,fz26,fz27,fz84,fz68],[2,6,1,1,1,1,1,10,1,6,3,(-1),8,2,2]⟩,⟨[fz45,fz59,fz47,fz61,fz63,fz51,fz64,fz65,fz54,fz82,fz83,fz32,fz27,fz84,fz68],[2,6,1,1,1,1,1,10,1,6,3,(-1),8,2,2]⟩,⟨[fz186,fz59,fz17,fz140,fz175,fz18,fz20,fz187,fz188,fz189,fz190,fz161,fz191,fz32,fz33,fz112,fz192,fz193],[12,(-2),26,4,14,16,24,13,4,13,56,19,6,(-46),80,44,11,56]⟩,⟨[fz186,fz59,fz17,fz140,fz175,fz18,fz20,fz187,fz188,fz189,fz190,fz149,fz191,fz32,fz33,fz112,fz192,fz193],[12,(-2),26,4,14,16,24,13,4,13,56,19,6,(-46),61,25,11,56]⟩,⟨[fz186,fz59,fz17,fz140,fz175,fz18,fz85,fz20,fz204,fz188,fz189,fz190,fz161,fz32,fz33,fz112,fz192,fz205],[9,(-10),5,5,10,5,3,18,5,5,5,16,8,(-15),52,13,4,4]⟩,⟨[fz186,fz59,fz17,fz140,fz175,fz18,fz85,fz20,fz204,fz188,fz189,fz190,fz149,fz32,fz33,fz112,fz192,fz205],[9,(-10),5,5,10,5,3,18,5,5,5,16,8,(-15),44,5,4,4]⟩]
private theorem fzk2:FQC.allOk 17 fzc2=true:=by decide +kernel
@[reducible] private noncomputable def fzc3:List FQC.C:=[⟨[fz16,fz35,fz17,fz36,fz37,fz19,fz20,fz21,fz22,fz38,fz23,fz39,fz24,fz25,fz26,fz27,fz40,fz41,fz29],[15,5,8,1,5,16,19,25,8,6,2,3,(-30),8,(-12),8,(-10),4,15]⟩,⟨[fz16,fz35,fz17,fz37,fz19,fz20,fz21,fz42,fz22,fz38,fz43,fz24,fz25,fz26,fz27,fz40,fz44,fz29],[4,4,3,1,12,6,8,3,3,2,1,(-8),6,1,16,(-1),4,4]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz19,fz20,fz21,fz30,fz22,fz38,fz43,fz39,fz24,fz31,fz26,fz27,fz29],[6,2,4,2,2,9,8,10,1,2,2,1,2,(-12),2,(-4),0,6]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz49,fz18,fz19,fz20,fz21,fz76,fz42,fz24,fz31,fz26,fz27,fz34,fz90,fz81],[8,20,19,16,1,36,16,76,10,4,48,19,32,19,1,32,44,6,40]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz49,fz18,fz19,fz20,fz21,fz76,fz42,fz24,fz31,fz32,fz27,fz34,fz90,fz81],[8,20,19,16,1,36,16,76,10,4,48,19,32,19,1,32,44,6,40]⟩]
private theorem fzk3:FQC.allOk 18 fzc3=true:=by decide +kernel
@[reducible] private noncomputable def fzc4:List FQC.C:=[⟨[fz45,fz46,fz47,fz48,fz49,fz50,fz51,fz52,fz53,fz54,fz55,fz56,fz57,fz26,fz27,fz58],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),0,18]⟩,⟨[fz45,fz46,fz47,fz48,fz49,fz50,fz51,fz52,fz53,fz54,fz55,fz56,fz57,fz32,fz27,fz58],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),0,18]⟩,⟨[fz45,fz46,fz47,fz48,fz49,fz50,fz51,fz52,fz53,fz54,fz55,fz56,fz57,fz32,fz33,fz58],[18,4,5,8,9,4,24,29,36,5,3,4,12,(-3),0,18]⟩,⟨[fz45,fz46,fz47,fz48,fz49,fz61,fz51,fz52,fz53,fz95,fz96,fz26,fz27,fz34,fz97,fz58],[20,12,2,12,14,2,44,48,44,19,4,12,80,15,4,24]⟩,⟨[fz45,fz46,fz47,fz48,fz49,fz61,fz51,fz52,fz53,fz95,fz96,fz32,fz27,fz34,fz97,fz58],[20,12,2,12,14,2,44,48,44,19,4,12,80,15,4,24]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz26,fz27,fz28],[4,2,1,6,6,1,4,2,(-4),(-2),0,1]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz26,fz27,fz34],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz26,fz27,fz40],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz32,fz27,fz28],[4,2,1,6,6,1,4,2,(-4),(-2),0,1]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz32,fz27,fz34],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz32,fz27,fz40],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz32,fz33,fz28],[4,2,1,6,6,1,4,2,(-4),(-2),0,1]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz32,fz33,fz34],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fz45,fz61,fz63,fz51,fz52,fz64,fz65,fz55,fz99,fz32,fz33,fz40],[4,2,1,6,6,1,4,2,(-4),(-2),0,(-1)]⟩,⟨[fz194,fz195,fz36,fz61,fz98,fz196,fz197,fz198,fz199,fz126,fz200,fz117,fz32,fz181,fz201,fz202],[8,30,10,10,6,16,15,15,72,31,5,(-50),64,56,8,72]⟩,⟨[fz194,fz195,fz36,fz61,fz98,fz196,fz197,fz198,fz199,fz203,fz200,fz117,fz32,fz181,fz201,fz202],[8,30,10,10,6,16,15,15,72,31,5,(-50),33,25,8,72]⟩,⟨[fz194,fz195,fz61,fz98,fz196,fz206,fz207,fz198,fz199,fz126,fz117,fz32,fz181,fz208,fz137,fz209],[4,9,2,6,8,5,9,9,36,33,(-11),32,28,(-20),0,8]⟩,⟨[fz194,fz195,fz36,fz61,fz98,fz196,fz207,fz198,fz199,fz203,fz200,fz117,fz32,fz181,fz208,fz137,fz209],[4,9,0,2,6,8,9,9,36,23,5,(-21),9,5,20,(-10),8]⟩,⟨[fz194,fz195,fz61,fz98,fz196,fz206,fz207,fz198,fz199,fz126,fz117,fz32,fz181,fz218,fz219,fz209],[4,9,2,6,8,5,9,9,36,33,(-11),32,28,20,0,8]⟩,⟨[fz194,fz195,fz61,fz98,fz196,fz206,fz207,fz198,fz199,fz203,fz200,fz117,fz32,fz218,fz219,fz209],[8,18,4,12,16,5,18,18,72,56,5,(-32),8,0,(-10),16]⟩]
private theorem fzk4:FQC.allOk 15 fzc4=true:=by decide +kernel
@[reducible] private noncomputable def fzc5:List FQC.C:=[⟨[fz45,fz59,fz47,fz60,fz49,fz61,fz62,fz63,fz51,fz52,fz64,fz65,fz55,fz56,fz66,fz67,fz68],[9,1,5,7,1,1,6,3,14,32,3,24,3,1,6,18,15]⟩,⟨[fz45,fz59,fz47,fz60,fz98,fz63,fz51,fz52,fz64,fz65,fz54,fz55,fz56,fz66,fz100],[18,4,2,4,1,3,23,29,3,24,6,3,4,(-12),6]⟩,⟨[fz45,fz59,fz47,fz60,fz98,fz63,fz51,fz52,fz64,fz65,fz54,fz55,fz56,fz99,fz100],[18,4,2,4,1,3,23,29,3,24,6,3,4,(-12),6]⟩,⟨[fz131,fz59,fz17,fz132,fz18,fz133,fz20,fz64,fz134,fz135,fz73,fz136,fz137,fz32,fz33,fz109,fz138],[132,(-182),6,52,160,4,34,1,6,52,6,52,13,(-574),432,(-300),178]⟩,⟨[fz131,fz59,fz17,fz132,fz18,fz133,fz20,fz64,fz134,fz135,fz145,fz136,fz137,fz32,fz33,fz109,fz138],[132,(-182),6,52,160,4,34,4,3,52,3,52,16,(-574),432,(-300),178]⟩,⟨[fz131,fz59,fz17,fz132,fz175,fz18,fz133,fz20,fz21,fz134,fz135,fz73,fz136,fz137,fz32,fz33,fz112],[10,(-14),7,4,7,12,7,16,26,7,4,7,30,14,(-23),32,22]⟩,⟨[fz131,fz59,fz17,fz132,fz175,fz18,fz133,fz20,fz21,fz134,fz135,fz73,fz136,fz176,fz32,fz33,fz112],[10,(-14),7,4,7,12,7,16,26,7,4,7,30,14,(-23),18,8]⟩,⟨[fz131,fz59,fz17,fz132,fz175,fz18,fz133,fz20,fz21,fz134,fz135,fz145,fz136,fz137,fz32,fz33,fz112],[46,(-84),14,24,56,44,28,68,30,7,24,7,54,28,(-82),80,34]⟩,⟨[fz131,fz59,fz17,fz132,fz175,fz18,fz133,fz20,fz21,fz134,fz135,fz145,fz136,fz176,fz32,fz33,fz112],[46,(-84),14,24,56,44,28,68,30,7,24,7,54,28,(-82),52,6]⟩,⟨[fz186,fz46,fz17,fz210,fz18,fz20,fz211,fz212,fz213,fz214,fz113,fz215,fz32,fz33,fz112,fz216,fz208,fz217],[4,6,9,0,8,8,5,9,9,36,27,6,(-17),5,1,4,(-6),14]⟩,⟨[fz186,fz46,fz17,fz18,fz85,fz20,fz211,fz212,fz213,fz214,fz113,fz215,fz32,fz33,fz220,fz221,fz217],[4,5,9,7,1,8,5,9,9,36,28,5,(-16),4,0,(-5),13]⟩]
private theorem fzk5:FQC.allOk 16 fzc5=true:=by decide +kernel
@[reducible] private noncomputable def fzc6:List FQC.C:=[⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz75,fz20,fz21,fz76,fz77,fz43,fz24,fz31,fz78,fz26,fz27,fz28,fz79,fz80],[48,40,7,16,40,16,28,128,160,100,7,40,(-80),7,112,(-23),192,20,32,32]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz75,fz20,fz21,fz76,fz77,fz43,fz24,fz31,fz78,fz32,fz27,fz28,fz79,fz80],[48,40,7,16,40,16,28,128,160,100,7,40,(-80),7,112,(-23),192,20,32,32]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz75,fz20,fz21,fz30,fz76,fz77,fz23,fz39,fz24,fz31,fz78,fz32,fz33,fz81],[48,4,1,32,4,28,6,68,68,2,84,1,12,16,(-32),1,24,(-29),(-96),16]⟩,⟨[fz16,fz35,fz17,fz36,fz85,fz20,fz77,fz43,fz24,fz31,fz86,fz26,fz27,fz28,fz87,fz88,fz89,fz90],[12,24,3,4,4,18,3,10,(-12),3,12,(-27),48,30,28,84,48,54]⟩,⟨[fz16,fz35,fz17,fz36,fz85,fz20,fz76,fz77,fz23,fz43,fz24,fz31,fz86,fz26,fz27,fz91,fz89,fz90,fz81],[100,24,3,4,34,178,148,3,30,38,(-40),3,12,(-27),160,90,48,40,60]⟩,⟨[fz16,fz35,fz17,fz92,fz20,fz21,fz76,fz42,fz38,fz24,fz31,fz78,fz86,fz26,fz27,fz28,fz93,fz89,fz80],[156,48,19,123,262,312,448,19,104,(-364),19,500,76,(-171),624,176,268,54,208]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz85,fz20,fz21,fz30,fz76,fz77,fz24,fz31,fz78,fz86,fz26,fz27,fz28,fz94],[16,40,3,32,8,32,20,32,4,156,3,(-16),3,152,16,(-35),64,4,12]⟩,⟨[fz16,fz35,fz17,fz36,fz92,fz18,fz19,fz20,fz77,fz24,fz31,fz78,fz86,fz32,fz27,fz28,fz88,fz89,fz90,fz80],[8,20,13,16,16,16,34,10,13,(-40),13,76,18,(-65),32,46,64,34,40,32]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz19,fz20,fz21,fz30,fz77,fz39,fz24,fz31,fz78,fz86,fz32,fz27,fz28,fz94],[56,28,39,80,12,48,162,62,80,14,39,32,(-56),39,100,8,(-103),(-160),14,18]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz85,fz19,fz20,fz77,fz39,fz24,fz31,fz78,fz86,fz32,fz27,fz91,fz90,fz81],[15,13,18,23,1,6,10,66,17,18,7,(-6),18,48,6,(-36),(-24),11,6,9]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz75,fz20,fz21,fz30,fz76,fz42,fz23,fz39,fz24,fz31,fz78,fz32,fz33,fz81],[43,5,1,31,4,26,6,61,61,2,80,1,10,15,(-30),1,24,(-27),(-88),13]⟩,⟨[fz16,fz35,fz17,fz36,fz37,fz18,fz75,fz19,fz20,fz21,fz76,fz42,fz39,fz24,fz31,fz78,fz32,fz33,fz34,fz81],[10,4,2,14,2,8,3,5,14,14,24,2,6,(-8),2,12,(-10),(-32),1,2]⟩]
private theorem fzk6:FQC.allOk 19 fzc6=true:=by decide +kernel
@[reducible] private noncomputable def fzc7:List FQC.C:=[⟨[fz45,fz98,fz51,fz52,fz53,fz55,fz40,fz58],[2,1,3,3,4,1,1,2]⟩,⟨[fz139,fz146,fz140,fz61,fz51,fz147,fz141,fz148,fz142,fz149,fz32,fz33,fz109,fz150],[38,(-52),20,46,10,3,2,12,14,3,(-170),141,(-85),52]⟩,⟨[fz101,fz102,fz103,fz47,fz105,fz51,fz159,fz107,fz160,fz32,fz33,fz109,fz137,fz161,fz143,fz144,fz162],[0,(-2),1,0,3,8,2,1,3,17,(-4),12,(-3),(-7),(-2),8,1]⟩,⟨[fz118,fz153,fz177,fz121,fz122,fz178,fz179,fz180,fz124,fz117,fz32,fz181,fz137,fz161,fz182],[4,8,3,8,1,9,9,36,16,(-8),32,28,(-32),3,1]⟩,⟨[fz118,fz153,fz177,fz121,fz122,fz178,fz179,fz180,fz124,fz117,fz32,fz181,fz137,fz161,fz183],[4,8,3,8,2,9,9,36,18,(-8),32,28,(-32),3,2]⟩,⟨[fz118,fz153,fz177,fz121,fz122,fz178,fz179,fz180,fz128,fz117,fz32,fz181,fz137,fz161,fz182],[4,8,3,8,1,9,9,36,16,(-8),16,12,(-32),3,1]⟩,⟨[fz118,fz153,fz177,fz121,fz122,fz178,fz179,fz180,fz128,fz117,fz32,fz181,fz137,fz161,fz183],[4,8,3,8,2,9,9,36,18,(-8),14,10,(-32),3,2]⟩,⟨[fz118,fz153,fz119,fz177,fz121,fz122,fz178,fz179,fz180,fz124,fz117,fz32,fz181,fz184,fz185],[4,7,1,4,8,1,9,9,36,19,(-7),32,28,36,4]⟩,⟨[fz118,fz153,fz119,fz177,fz121,fz122,fz178,fz179,fz180,fz128,fz117,fz32,fz181,fz184,fz185],[4,7,1,4,8,1,9,9,36,19,(-7),13,9,36,4]⟩]
private theorem fzk7:FQC.allOk 14 fzc7=true:=by decide +kernel
@[reducible] private noncomputable def fzc8:List FQC.C:=[⟨[fz101,fz102,fz103,fz47,fz104,fz105,fz51,fz106,fz107,fz108,fz26,fz27,fz109,fz110],[39,(-68),27,35,28,5,78,3,27,3,(-27),204,(-3),4]⟩,⟨[fz101,fz102,fz103,fz47,fz61,fz105,fz51,fz106,fz107,fz108,fz26,fz27,fz109,fz111],[13,(-18),9,14,7,4,26,1,9,1,(-16),68,(-1),1]⟩,⟨[fz101,fz102,fz103,fz47,fz61,fz104,fz105,fz51,fz106,fz107,fz108,fz26,fz27,fz112],[13,(-20),9,13,4,4,3,26,1,9,1,(-13),68,1]⟩,⟨[fz101,fz102,fz103,fz47,fz104,fz105,fz51,fz106,fz107,fz113,fz26,fz27,fz110],[39,(-68),27,35,28,5,78,3,27,3,(-27),201,4]⟩,⟨[fz101,fz102,fz103,fz47,fz61,fz105,fz51,fz106,fz107,fz113,fz26,fz27,fz111],[13,(-18),9,14,7,4,26,1,9,1,(-16),67,1]⟩,⟨[fz101,fz102,fz103,fz47,fz61,fz98,fz105,fz51,fz106,fz107,fz108,fz32,fz27,fz109],[13,(-18),9,14,7,1,4,26,1,9,1,(-16),68,(-1)]⟩,⟨[fz101,fz102,fz103,fz47,fz61,fz98,fz105,fz51,fz106,fz107,fz108,fz32,fz27,fz112],[13,(-18),9,14,7,1,4,26,1,9,1,(-16),68,1]⟩,⟨[fz101,fz102,fz103,fz47,fz61,fz98,fz105,fz51,fz106,fz107,fz113,fz32,fz27],[13,(-18),9,14,7,1,4,26,1,9,1,(-16),67]⟩,⟨[fz139,fz102,fz140,fz47,fz105,fz51,fz141,fz142,fz32,fz33,fz109,fz143,fz144],[1,(-5),4,9,3,8,1,1,11,0,10,(-1),7]⟩,⟨[fz139,fz102,fz140,fz47,fz105,fz51,fz141,fz142,fz32,fz33,fz109,fz143,fz144],[1,(-5),4,9,3,8,1,1,11,0,10,(-1),7]⟩,⟨[fz139,fz102,fz140,fz47,fz105,fz51,fz141,fz142,fz32,fz33,fz109,fz143,fz144],[1,(-5),4,9,3,8,1,1,11,0,10,(-1),7]⟩,⟨[fz118,fz153,fz119,fz121,fz122,fz165,fz166,fz124,fz117,fz32,fz161,fz108,fz167],[4,2,6,4,5,28,28,5,(-2),32,(-20),0,4]⟩,⟨[fz118,fz153,fz119,fz121,fz122,fz165,fz166,fz128,fz117,fz32,fz125,fz161,fz108,fz167],[4,2,6,4,5,28,28,5,(-2),27,5,(-20),0,4]⟩,⟨[fz118,fz119,fz168,fz121,fz122,fz165,fz166,fz124,fz117,fz32,fz125,fz169,fz170,fz127],[4,10,4,8,1,36,36,1,2,32,8,36,4,(-2)]⟩,⟨[fz118,fz119,fz168,fz121,fz122,fz165,fz166,fz128,fz117,fz32,fz125,fz169,fz170,fz127],[4,10,4,8,1,36,36,1,2,31,9,36,4,(-2)]⟩,⟨[fz101,fz102,fz103,fz98,fz105,fz51,fz106,fz107,fz57,fz108,fz32,fz33,fz112],[6,(-4),2,8,4,12,1,2,28,1,(-30),40,22]⟩,⟨[fz101,fz102,fz103,fz98,fz105,fz51,fz106,fz107,fz57,fz113,fz32,fz33,fz112],[6,(-4),2,8,4,12,1,2,28,1,(-30),39,21]⟩]
private theorem fzk8:FQC.allOk 13 fzc8=true:=by decide +kernel
@[reducible] private noncomputable def fzc9:List FQC.C:=[⟨[fz118,fz119,fz120,fz121,fz122,fz123,fz124,fz117,fz32,fz125,fz108,fz126,fz127],[4,10,4,8,1,36,1,(-34),32,(-28),0,4,(-2)]⟩,⟨[fz118,fz119,fz120,fz121,fz122,fz123,fz128,fz117,fz32,fz125,fz108,fz126,fz127],[4,10,4,8,1,36,1,(-34),31,(-27),0,4,(-2)]⟩,⟨[fz118,fz119,fz120,fz121,fz122,fz123,fz124,fz117,fz32,fz125,fz129,fz130,fz127],[4,10,4,8,1,36,1,(-34),32,(-28),0,4,(-2)]⟩,⟨[fz118,fz119,fz120,fz121,fz122,fz123,fz128,fz117,fz32,fz125,fz129,fz130,fz127],[4,10,4,8,1,36,1,(-34),31,(-27),0,4,(-2)]⟩,⟨[fz118,fz153,fz154,fz155,fz117,fz32,fz125,fz108,fz126,fz156,fz157,fz158],[1,2,3,(-1),(-10),8,(-7),(-5),4,4,1,3]⟩,⟨[fz118,fz119,fz120,fz121,fz163,fz154,fz117,fz32,fz125,fz108,fz126,fz127,fz164],[1,3,1,2,10,9,1,8,3,(-9),1,(-1),1]⟩]
private theorem fzk9:FQC.allOk 12 fzc9=true:=by decide +kernel
@[reducible] private noncomputable def fzc10:List FQC.C:=[⟨[fz118,fz119,fz151,fz121,fz123,fz117,fz32,fz125,fz126,fz124,fz127,fz152],[4,11,5,9,38,(-35),32,(-28),(-2),5,(-3),1]⟩]
private theorem fzk10:FQC.allOk 11 fzc10=true:=by decide +kernel
@[reducible] private noncomputable def fzc11:List FQC.C:=[⟨[fz171,fz116,fz117,fz172,fz173],[0,(-2),0,1,(-1)]⟩,⟨[fz171,fz116,fz117,fz172,fz174],[0,(-2),0,1,1]⟩]
private theorem fzk11:FQC.allOk 8 fzc11=true:=by decide +kernel
end ProximityPrize.SubmissionBinaryLower

set_option linter.all false

section UnitFrame53Part3
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxRecDepth 9000
set_option maxHeartbeats 2800000 in
theorem companionFrame53_3 {k l s a d o Z i b e:ℤ}
  (m:0 ≤ i)
  (f:0≤b)
  (n:0 ≤ -i+e)
  (p:0≤1-e)
  (q:0≤1+2*d-o)
  (r:0 ≤ -a-2*d+3*o+i)
  (t:0≤1-Z)
  (g:0≤a-Z)
  (h:0 ≤ -l+2*s-o)
  (u:0 ≤ -d+o-Z+i)
  (j:0≤15*k-20*s+3*a+6*d+2*o-Z+50*i-2*b)
  (c:0 ≤ -1-d∨0≤d)
  (v:0 ≤ -1-o∨0≤o) :
    0≤3*k-2*l+a+2*d-o-2*Z+11*i:=by
 by_contra! hneg
 have hc:3*k-2*l+a+2*d-o-2*Z+11*i ≤ -1:=by clear * - hneg; omega
 rcases c with c|c
 ·exact FQC.f10 fzk0 0 ⟨hc,f,n,p,q,r,g,h,j,c,trivial⟩
 ·exact FQC.f9 fzk1 0 ⟨hc,m,f,t,g,h,u,j,c,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame53Part3

section UnitFrame52Fourth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 7000000 in
theorem frame524 {o g a y m k l R T d pole₀ π₀ zd i e b v H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s6:H≥0)
  (s9:y≥0)
  (s10:y≤1)
  (s13:a≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s27:4*pole₀≤π₀+1-y)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s31:9*k-l-10*pole₀+2*a+4*d-o-3*(a%2)+31*i+3*H≥0)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s33:9*k-12*pole₀+2*a+4*d-2*(a%2)+30*i+2*H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s36:v=R+T-4∨v=R+T)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s60:k+2*i≥4∨k+2*i=2∨k+2*i=0)
  (s85:pole₀≤0∨pole₀≥1)
  (s111:d≤2∨d≥3)
  (s121:zd≤0∨zd≥1)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s192:o-l+2*zd-2*a-4*R ≤ -8∨o-l+2*zd-2*a-4*R≥0)
  (s198:v-2*T ≤ -8∨v-2*T≥0)
  (s199:v-2*T≤0∨v-2*T≥8) :
  0≤10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H:=by
 by_contra! hneg
 have hc:10*k-2*l-7*pole₀+3*a+5*d-3*o-2*(a%2)+33*i-4*b+2*zd+v+R+2*H ≤ -1:=by clear * - hneg; omega
 rcases s199 with s199 | s199
 ·rcases s36 with s36 | s36
  ·rcases s198 with s198 | s198
   ·rcases s60 with s60 | s60 | s60
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 0 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 1 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 2 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 3 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 4 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 5 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 6 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 7 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 8 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 9 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 10 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 11 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
    ·rcases s47 with s47 | s47 | s47
     ·rcases s37 with s37 | s37
      ·rcases s85 with s85 | s85
       ·exact FQC.f18 fzk3 0 ⟨hc,s0,s4,s6,s10,s20,s23,s24,s29,s31,s32,s35,s36,s37,s47.1,s47.2,s60,s85,s198,trivial⟩
       ·exact FQC.f18 fzk3 1 ⟨hc,s0,s4,s10,s20,s23,s24,s27,s29,s31,s33,s36,s37,s47.1,s47.2,s60,s85,s198,trivial⟩
      ·exact FQC.f18 fzk3 2 ⟨hc,s0,s4,s6,s10,s20,s23,s24,s25,s29,s31,s33,s35,s36,s37,s47.1,s47.2,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 12 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 13 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
     ·rcases s37 with s37 | s37
      ·exact FQC.f17 fzk2 14 ⟨hc,s4,s15,s20,s23,s24,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f17 fzk2 15 ⟨hc,s4,s15,s20,s23,s24,s25,s29,s32,s36,s37,s47.1,s47.2,s60,s198,trivial⟩
   ·rcases s38 with s38 | s38 | s38
    ·rcases s47 with s47 | s47 | s47
     ·exact FQC.f15 fzk4 0 ⟨hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47.1,s47.2,s198,trivial⟩
     ·exact FQC.f15 fzk4 1 ⟨hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47.1,s47.2,s198,trivial⟩
     ·exact FQC.f15 fzk4 2 ⟨hc,s0,s6,s10,s13,s17,s23,s24,s26,s31,s32,s35,s38,s47.1,s47.2,s198,trivial⟩
    ·exact FQC.f16 fzk5 0 ⟨hc,s0,s6,s10,s13,s15,s17,s20,s23,s24,s25,s26,s32,s35,s36,s38,s198,trivial⟩
    ·rcases s37 with s37 | s37
     ·exact FQC.f17 fzk2 16 ⟨hc,s0,s6,s10,s13,s15,s20,s23,s24,s26,s28,s31,s32,s35,s37,s198,trivial⟩
     ·rcases s60 with s60 | s60 | s60
      ·rcases s192 with s192 | s192
       ·rcases s47 with s47 | s47 | s47
        ·exact FQC.f19 fzk6 0 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s26,s28,s33,s36,s37,s38,s47.1,s47.2,s60,s192,s199,trivial⟩
        ·exact FQC.f19 fzk6 1 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s26,s28,s33,s36,s37,s38,s47.1,s47.2,s60,s192,s199,trivial⟩
        ·exact FQC.f19 fzk6 2 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s25,s26,s28,s32,s35,s36,s37,s38,s47.1,s47.2,s198,trivial⟩
       ·rcases s47 with s47 | s47 | s47
        ·rcases s44 with s44 | s44
         ·exact FQC.f17 fzk2 17 ⟨hc,s0,s6,s15,s20,s23,s25,s26,s31,s38,s44,s47.1,s47.2,s192,s198,trivial⟩
         ·rcases s181 with s181 | s181
          ·rcases s111 with s111 | s111
           ·rcases s121 with s121 | s121
            ·exact FQC.f19 fzk6 3 ⟨hc,s0,s4,s6,s16,s23,s28,s33,s36,s37,s44,s47.1,s47.2,s60,s111,s121,s181,s192,trivial⟩
            ·exact FQC.f19 fzk6 4 ⟨hc,s0,s4,s6,s16,s23,s26,s28,s32,s33,s36,s37,s44,s47.1,s47.2,s121,s181,s192,s198,trivial⟩
           ·exact FQC.f19 fzk6 5 ⟨hc,s0,s4,s9,s23,s24,s26,s27,s31,s36,s37,s38,s44,s47.1,s47.2,s60,s111,s181,s199,trivial⟩
          ·exact FQC.f19 fzk6 6 ⟨hc,s0,s4,s6,s10,s16,s23,s24,s25,s26,s28,s36,s37,s38,s44,s47.1,s47.2,s60,s181,trivial⟩
        ·rcases s44 with s44 | s44
         ·exact FQC.f17 fzk2 18 ⟨hc,s0,s6,s15,s20,s23,s25,s26,s31,s38,s44,s47.1,s47.2,s192,s198,trivial⟩
         ·rcases s121 with s121 | s121
          ·rcases s181 with s181 | s181
           ·exact FQC.f19 fzk6 7 ⟨hc,s0,s4,s6,s9,s15,s20,s23,s28,s36,s37,s38,s44,s47.1,s47.2,s60,s121,s181,s192,s199,trivial⟩
           ·exact FQC.f19 fzk6 8 ⟨hc,s0,s4,s6,s10,s15,s20,s23,s24,s25,s28,s35,s36,s37,s38,s44,s47.1,s47.2,s60,s181,trivial⟩
          ·exact FQC.f19 fzk6 9 ⟨hc,s0,s4,s6,s10,s15,s16,s20,s23,s28,s35,s36,s37,s38,s44,s47.1,s47.2,s121,s192,s198,trivial⟩
        ·exact FQC.f19 fzk6 10 ⟨hc,s0,s4,s6,s10,s15,s19,s23,s24,s25,s26,s27,s32,s35,s36,s37,s38,s47.1,s47.2,s198,trivial⟩
      ·rcases s47 with s47 | s47 | s47
       ·rcases s192 with s192 | s192
        ·exact FQC.f15 fzk4 3 ⟨hc,s0,s6,s10,s13,s15,s23,s24,s26,s33,s36,s47.1,s47.2,s60,s192,s198,trivial⟩
        ·exact FQC.f18 fzk3 3 ⟨hc,s0,s4,s6,s10,s13,s15,s20,s23,s24,s26,s27,s36,s37,s47.1,s47.2,s60,s192,s198,trivial⟩
       ·rcases s192 with s192 | s192
        ·exact FQC.f15 fzk4 4 ⟨hc,s0,s6,s10,s13,s15,s23,s24,s26,s33,s36,s47.1,s47.2,s60,s192,s198,trivial⟩
        ·exact FQC.f18 fzk3 4 ⟨hc,s0,s4,s6,s10,s13,s15,s20,s23,s24,s26,s27,s36,s37,s47.1,s47.2,s60,s192,s198,trivial⟩
       ·exact FQC.f19 fzk6 11 ⟨hc,s0,s4,s6,s10,s15,s19,s20,s23,s24,s26,s27,s35,s36,s37,s38,s47.1,s47.2,s60,s198,trivial⟩
      ·exact FQC.f14 fzk7 0 ⟨hc,s16,s23,s24,s26,s32,s60,s198,trivial⟩
  ·rcases s47 with s47 | s47 | s47
   ·rcases s60 with s60 | s60 | s60
    ·exact FQC.f15 fzk4 5 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQC.f15 fzk4 6 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQC.f15 fzk4 7 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
   ·rcases s60 with s60 | s60 | s60
    ·exact FQC.f15 fzk4 8 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQC.f15 fzk4 9 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQC.f15 fzk4 10 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
   ·rcases s60 with s60 | s60 | s60
    ·exact FQC.f15 fzk4 11 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQC.f15 fzk4 12 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
    ·exact FQC.f15 fzk4 13 ⟨hc,s15,s20,s23,s24,s25,s26,s32,s36,s47.1,s47.2,s60,trivial⟩
 ·rcases s36 with s36 | s36
  ·exact FQC.f16 fzk5 1 ⟨hc,s0,s6,s10,s16,s20,s23,s24,s25,s26,s31,s32,s35,s36,s199,trivial⟩
  ·exact FQC.f16 fzk5 2 ⟨hc,s0,s6,s10,s16,s20,s23,s24,s25,s26,s31,s32,s35,s36,s199,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame52Fourth

section UnitFrame52Eighth
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 7000000 in
theorem frame528 {o g a y m k l R T d pole₀ π₀ zd i e b H:ℤ}
  (s0:o=2*d+y)
  (s4:i≤e)
  (s7:H+i≤1)
  (s9:y≥0)
  (s15:(a%2)≤1)
  (s16:(a%2)≤a)
  (s17:(a%2)≤d+y+i)
  (s21:2*o+y-a ≥ -i)
  (s23:l≤2*pole₀-o)
  (s24:zd≥0)
  (s25:4*R ≥ -m-2*i-2*a)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:17*k-l-20*pole₀+5*a+10*d-3*o-3*(a%2)+56*i-8*b+zd+2*R+4*H≥0)
  (s34:10*k-13*pole₀+3*a+4*d-2*(a%2)+33*i-4*b+R+H≥0)
  (s35:12*k-l-13*pole₀+5*a+7*d-3*o-2*(a%2)+39*i-12*b+zd+3*R+H≥0)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s38:pole₀≤0∨pole₀ ≤ -zd-R∨pole₀ ≤ -g-T)
  (s41:m=0∨k≥m-2*i+b)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s47:i=0∧b=0∨i=1∧b=0∨i=1∧b=1)
  (s51:k = -2*i∨k≥2-2*i)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s64:2*(o+2*g)≥3*m∨2*R=o+2*g-m-i-a)
  (s127:l-y≤0∨l-y≥2)
  (s134:a-(a%2)≤2∨a-(a%2)≥4)
  (s181:o+2*g-l-2*a-4*R≤0∨o+2*g-l-2*a-4*R≥8)
  (s199:R-T≤0∨R-T≥8) :
  0≤7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R:=by
 by_contra! hneg
 have hc:7*k-2*l-5*pole₀+2*a-2*(a%2)+24*i-8*b+R ≤ -1:=by clear * - hneg; omega
 rcases s47 with s47 | s47 | s47
 ·rcases s41 with s41 | s41
  ·rcases s51 with s51 | s51
   ·rcases s134 with s134 | s134
    ·exact FQC.f13 fzk8 0 ⟨hc,s0,s7,s9,s17,s21,s23,s25,s34,s41,s47.1,s47.2,s51,s134,trivial⟩
    ·exact FQC.f13 fzk8 1 ⟨hc,s0,s7,s9,s15,s21,s23,s25,s34,s41,s47.1,s47.2,s51,s134,trivial⟩
   ·exact FQC.f13 fzk8 2 ⟨hc,s0,s7,s9,s15,s17,s21,s23,s25,s34,s41,s47.1,s47.2,s51,trivial⟩
  ·rcases s134 with s134 | s134
   ·exact FQC.f13 fzk8 3 ⟨hc,s0,s7,s9,s17,s21,s23,s25,s34,s41,s47.1,s47.2,s134,trivial⟩
   ·exact FQC.f13 fzk8 4 ⟨hc,s0,s7,s9,s15,s21,s23,s25,s34,s41,s47.1,s47.2,s134,trivial⟩
 ·rcases s41 with s41 | s41
  ·rcases s51 with s51 | s51
   ·exact FQC.f13 fzk8 5 ⟨hc,s0,s7,s9,s15,s16,s21,s23,s25,s34,s41,s47.1,s47.2,s51,trivial⟩
   ·exact FQC.f13 fzk8 6 ⟨hc,s0,s7,s9,s15,s16,s21,s23,s25,s34,s41,s47.1,s47.2,s51,trivial⟩
  ·exact FQC.f13 fzk8 7 ⟨hc,s0,s7,s9,s15,s16,s21,s23,s25,s34,s41,s47.1,s47.2,trivial⟩
 ·rcases s51 with s51 | s51
  ·rcases s62 with s62 | s62 | s62
   ·rcases s38 with s38 | s38 | s38
    ·rcases s59 with s59 | s59 | s59
     ·exact FQC.f9 fzk1 1 ⟨hc,s4,s47.1,s47.2,s59,trivial⟩
     ·rcases s41 with s41 | s41
      ·exact FQC.f12 fzk9 0 ⟨hc,s16,s21,s23,s25,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s62,trivial⟩
      ·exact FQC.f12 fzk9 1 ⟨hc,s16,s21,s23,s25,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s62,trivial⟩
     ·rcases s41 with s41 | s41
      ·exact FQC.f12 fzk9 2 ⟨hc,s16,s21,s23,s25,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s62,trivial⟩
      ·exact FQC.f12 fzk9 3 ⟨hc,s16,s21,s23,s25,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s62,trivial⟩
    ·rcases s41 with s41 | s41
     ·rcases s37 with s37 | s37
      ·rcases s127 with s127 | s127
       ·exact FQC.f16 fzk5 3 ⟨hc,s0,s4,s7,s15,s21,s23,s25,s29,s35,s37,s38,s41,s47.1,s47.2,s51,s127,trivial⟩
       ·exact FQC.f13 fzk8 8 ⟨hc,s0,s7,s9,s21,s23,s32,s38,s47.1,s47.2,s51,s62,s127,trivial⟩
      ·rcases s127 with s127 | s127
       ·exact FQC.f16 fzk5 4 ⟨hc,s0,s4,s7,s15,s21,s23,s25,s29,s35,s37,s38,s41,s47.1,s47.2,s51,s127,trivial⟩
       ·exact FQC.f13 fzk8 9 ⟨hc,s0,s7,s9,s21,s23,s32,s38,s47.1,s47.2,s51,s62,s127,trivial⟩
     ·rcases s127 with s127 | s127
      ·exact FQC.f14 fzk7 1 ⟨hc,s0,s7,s15,s23,s25,s32,s35,s38,s41,s47.1,s47.2,s51,s127,trivial⟩
      ·exact FQC.f13 fzk8 10 ⟨hc,s0,s7,s9,s21,s23,s32,s38,s47.1,s47.2,s51,s62,s127,trivial⟩
    ·rcases s59 with s59 | s59 | s59
     ·exact FQC.f9 fzk1 2 ⟨hc,s4,s47.1,s47.2,s59,trivial⟩
     ·rcases s181 with s181 | s181
      ·rcases s43 with s43 | s43
       ·exact FQC.f11 fzk10 0 ⟨hc,s16,s21,s23,s43,s47.1,s47.2,s51,s59.1,s59.2,s62,s181,trivial⟩
       ·rcases s199 with s199 | s199
        ·rcases s127 with s127 | s127
         ·exact FQC.f12 fzk9 4 ⟨hc,s15,s38,s43,s47.1,s47.2,s51,s59.1,s59.2,s127,s181,s199,trivial⟩
         ·exact FQC.f14 fzk7 2 ⟨hc,s0,s7,s9,s21,s23,s26,s34,s38,s47.1,s47.2,s51,s59.1,s59.2,s62,s127,s199,trivial⟩
        ·exact FQC.f12 fzk9 5 ⟨hc,s16,s21,s23,s26,s38,s47.1,s47.2,s51,s59.1,s59.2,s62,s199,trivial⟩
      ·rcases s41 with s41 | s41
       ·exact FQC.f13 fzk8 11 ⟨hc,s15,s16,s23,s25,s26,s38,s41,s47.1,s47.2,s59.1,s59.2,s181,trivial⟩
       ·exact FQC.f13 fzk8 12 ⟨hc,s15,s16,s23,s25,s26,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s181,trivial⟩
     ·rcases s41 with s41 | s41
      ·exact FQC.f13 fzk8 13 ⟨hc,s16,s21,s23,s25,s26,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s62,trivial⟩
      ·exact FQC.f13 fzk8 14 ⟨hc,s16,s21,s23,s25,s26,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s62,trivial⟩
   ·exact FQC.f8 fzk11 0 ⟨hc,s47.1,s47.2,s51,s62,trivial⟩
   ·exact FQC.f8 fzk11 1 ⟨hc,s47.1,s47.2,s51,s62,trivial⟩
  ·rcases s38 with s38 | s38 | s38
   ·rcases s41 with s41 | s41
    ·exact FQC.f13 fzk8 15 ⟨hc,s0,s7,s16,s21,s23,s25,s34,s38,s41,s47.1,s47.2,s51,trivial⟩
    ·exact FQC.f13 fzk8 16 ⟨hc,s0,s7,s16,s21,s23,s25,s34,s38,s41,s47.1,s47.2,s51,trivial⟩
   ·rcases s37 with s37 | s37
    ·rcases s41 with s41 | s41
     ·exact FQC.f16 fzk5 5 ⟨hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47.1,s47.2,s51,trivial⟩
     ·exact FQC.f16 fzk5 6 ⟨hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47.1,s47.2,s51,trivial⟩
    ·rcases s41 with s41 | s41
     ·exact FQC.f16 fzk5 7 ⟨hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47.1,s47.2,s51,trivial⟩
     ·exact FQC.f16 fzk5 8 ⟨hc,s0,s4,s7,s9,s15,s21,s23,s24,s29,s35,s37,s38,s41,s47.1,s47.2,s51,trivial⟩
   ·rcases s37 with s37 | s37
    ·rcases s59 with s59 | s59 | s59
     ·exact FQC.f9 fzk1 3 ⟨hc,s4,s47.1,s47.2,s59,trivial⟩
     ·rcases s41 with s41 | s41
      ·rcases s64 with s64 | s64
       ·exact FQC.f14 fzk7 3 ⟨hc,s15,s21,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
       ·exact FQC.f14 fzk7 4 ⟨hc,s15,s21,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
      ·rcases s64 with s64 | s64
       ·exact FQC.f14 fzk7 5 ⟨hc,s15,s21,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
       ·exact FQC.f14 fzk7 6 ⟨hc,s15,s21,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
     ·rcases s41 with s41 | s41
      ·exact FQC.f14 fzk7 7 ⟨hc,s15,s16,s21,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,trivial⟩
      ·exact FQC.f14 fzk7 8 ⟨hc,s15,s16,s21,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,trivial⟩
    ·rcases s64 with s64 | s64
     ·rcases s199 with s199 | s199
      ·rcases s41 with s41 | s41
       ·rcases s44 with s44 | s44
        ·exact FQC.f17 fzk2 19 ⟨hc,s0,s4,s7,s9,s15,s23,s29,s34,s37,s38,s41,s44,s47.1,s47.2,s51,s64,s199,trivial⟩
        ·exact FQC.f15 fzk4 14 ⟨hc,s4,s9,s15,s16,s23,s29,s37,s38,s41,s44,s47.1,s47.2,s51,s64,s199,trivial⟩
       ·rcases s44 with s44 | s44
        ·exact FQC.f17 fzk2 20 ⟨hc,s0,s4,s7,s9,s15,s23,s29,s34,s37,s38,s41,s44,s47.1,s47.2,s51,s64,s199,trivial⟩
        ·exact FQC.f15 fzk4 15 ⟨hc,s4,s9,s15,s16,s23,s29,s37,s38,s41,s44,s47.1,s47.2,s51,s64,s199,trivial⟩
      ·rcases s41 with s41 | s41
       ·exact FQC.f17 fzk2 21 ⟨hc,s0,s4,s7,s9,s15,s16,s23,s28,s34,s37,s38,s41,s47.1,s47.2,s51,s64,s199,trivial⟩
       ·exact FQC.f17 fzk2 22 ⟨hc,s0,s4,s7,s9,s15,s16,s23,s28,s34,s37,s38,s41,s47.1,s47.2,s51,s64,s199,trivial⟩
     ·rcases s59 with s59 | s59 | s59
      ·exact FQC.f9 fzk1 4 ⟨hc,s4,s47.1,s47.2,s59,trivial⟩
      ·rcases s41 with s41 | s41
       ·exact FQC.f15 fzk4 16 ⟨hc,s4,s15,s16,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
       ·rcases s44 with s44 | s44
        ·exact FQC.f16 fzk5 9 ⟨hc,s0,s4,s9,s15,s23,s25,s28,s37,s38,s41,s44,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
        ·exact FQC.f15 fzk4 17 ⟨hc,s4,s9,s15,s16,s23,s28,s37,s38,s41,s44,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
      ·rcases s41 with s41 | s41
       ·exact FQC.f15 fzk4 18 ⟨hc,s4,s15,s16,s23,s25,s28,s37,s38,s41,s47.1,s47.2,s51,s59.1,s59.2,s64,trivial⟩
       ·rcases s44 with s44 | s44
        ·exact FQC.f16 fzk5 10 ⟨hc,s0,s4,s15,s16,s23,s25,s28,s37,s38,s41,s44,s47.1,s47.2,s59.1,s59.2,s64,trivial⟩
        ·exact FQC.f15 fzk4 19 ⟨hc,s4,s15,s16,s23,s25,s28,s37,s38,s41,s44,s47.1,s47.2,s59.1,s59.2,s64,trivial⟩
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame52Eighth

section UnitFrame52Even
set_option maxRecDepth 6500
namespace ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
set_option maxHeartbeats 8000000 in
theorem frame523 {o g a y m k l R T d pole₀ π₀ zd i e b v H Ex:ℤ}
  (s0:o=2*d+y)
  (s1:i≥0)
  (s2:b ≤ i)
  (s4:i≤e)
  (s6:H≥0)
  (s8:Ex≥H)
  (s13:a≥0)
  (s16:(a%2)≤a)
  (s18:m≥0)
  (s19:2*(o+2*g)≥m)
  (s20:k≥m-2*i)
  (s21:2*o+y-a ≥ -i)
  (s24:zd≥0)
  (s26:T+k+3*i≥0)
  (s28:4*T ≥ -π₀-1)
  (s29:4*R ≥ -π₀-1+e)
  (s32:21*k-20*pole₀+6*a+4*d+68*i-4*b+8*v≥0)
  (s36:2*v≥R+T-2)
  (s37:π₀≤2*m+a+3*i∨π₀≤4*m+4*i-e)
  (s39:4*R≥m-2*i-2*a∨2*R≥o+2*g-m-i-a)
  (s43:pole₀≤0∨l=2*pole₀-o)
  (s44:2*R≥2*d+2*y-2*g-2*a∨4*R≥2*y-8*g-2*a+m-2)
  (s46:y=0∨y=1)
  (s54:d = -1∨d=0∨d≥1)
  (s59:e=0∨g=0∧y=0∨g≥1∧y=1)
  (s61:(a%2)=0∨k = -2∨k=2∨k≥6)
  (s62:(a%2)=1∨k=0∨k≥4)
  (s65:pole₀≤0∨4*pole₀≤π₀-4*zd∨4*pole₀ ≤ -y-4*T)
  (s69:e=0∨i=1∨a=0∨Ex≥1)
  (s73:m=0∨a≥m-e+i∨m≥a+e-i+2)
  (s74:b=0∨m=0∨k≥m-2*i+1)
  (s75:v ≤ -2∨v ≥ -1)
  (s76:R ≤ -1∨R≥0)
  (s77:a-(a%2)≤2∨a-(a%2)≥4)
  (s83:v-T ≤ -2∨v-T≥0)
  (s86:2*y-o-l+2*g-2*a ≤ -8∨2*y-o-l+2*g-2*a ≥ -4)
  (s91:v-T≤0∨v-T≥2)
  (s94:a-(a%2)≤6∨a-(a%2)≥8) :
  0≤6*k-pole₀+2*a+23*i-5*b+7*v+Ex:=by
 rcases s91 with s91 | s91
 ·rcases s43 with s43 | s43
  ·rcases s37 with s37 | s37
   ·rcases s61 with s61 | s61 | s61 | s61
    ·rcases s62 with s62 | s62 | s62
     ·clear * - s61 s62; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s20 s26 s28 s29 s36 s37 s43 s61 s62 s76 s77 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s62; omega
    ·clear * - s2 s4 s6 s8 s16 s18 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s16 s20 s26 s28 s29 s36 s37 s43 s61 s62 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s20 s28 s29 s36 s37 s43 s61; omega
   ·rcases s62 with s62 | s62 | s62
    ·rcases s61 with s61 | s61 | s61 | s61
     ·clear * - s61 s62; omega
     ·clear * - s1 s2 s4 s6 s8 s16 s19 s20 s28 s29 s36 s37 s39 s43 s61 s62 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s16 s19 s20 s26 s28 s29 s36 s37 s39 s43 s61 s62 s74 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s19 s20 s26 s28 s36 s37 s39 s43 s61 s91; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s29 s36 s37 s39 s43 s62 s74 s83; omega
    ·clear * - s1 s2 s4 s6 s8 s13 s19 s20 s26 s28 s36 s37 s39 s43 s62; omega
  ·rcases s37 with s37 | s37
   ·rcases s77 with s77 | s77
    ·rcases s65 with s65 | s65 | s65
     ·rcases s76 with s76 | s76
      ·clear * - s1 s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s61 s65 s76 s77 s83; omega
      ·clear * - s1 s2 s6 s8 s13 s16 s18 s20 s26 s28 s36 s37 s62 s65 s76 s83; omega
     ·rcases s61 with s61 | s61 | s61 | s61
      ·clear * - s1 s2 s4 s6 s8 s13 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s76 s77 s83; omega
      ·clear * - s2 s4 s6 s8 s16 s18 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s61 s65; omega
     ·rcases s83 with s83 | s83
      ·clear * - s1 s2 s4 s6 s8 s18 s20 s29 s36 s37 s46 s65 s83; omega
      ·rcases s61 with s61 | s61 | s61 | s61
       ·rcases s62 with s62 | s62 | s62
        ·clear * - s61 s62; omega
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s83; omega
       ·rcases s62 with s62 | s62 | s62
        ·clear * - s2 s6 s8 s16 s20 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
        ·clear * - s61 s62; omega
        ·clear * - s61 s62; omega
       ·clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
       ·clear * - s1 s2 s6 s8 s20 s28 s37 s46 s61 s65 s83; omega
    ·rcases s75 with s75 | s75
     ·rcases s61 with s61 | s61 | s61 | s61
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s2 s4 s6 s8 s18 s20 s26 s28 s29 s36 s37 s65 s75 s83; omega
       ·clear * - s2 s4 s6 s8 s20 s24 s26 s28 s29 s36 s37 s61 s62 s65 s75 s83 s94; omega
       ·clear * - s2 s4 s6 s8 s20 s26 s28 s29 s36 s37 s46 s61 s62 s65 s75 s83; omega
      ·clear * - s2 s4 s6 s8 s18 s20 s24 s26 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75 s83; omega
      ·clear * - s1 s2 s4 s6 s8 s20 s24 s28 s29 s36 s37 s46 s61 s65 s75; omega
     ·rcases s61 with s61 | s61 | s61 | s61
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s1 s2 s6 s8 s61 s62 s65 s75 s77; omega
       ·clear * - s1 s2 s6 s8 s20 s24 s37 s61 s62 s65 s75 s77; omega
       ·clear * - s1 s2 s6 s8 s26 s46 s61 s62 s65 s75 s77; omega
      ·rcases s62 with s62 | s62 | s62
       ·clear * - s2 s6 s8 s18 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
       ·clear * - s61 s62; omega
       ·clear * - s61 s62; omega
      ·rcases s62 with s62 | s62 | s62
       ·clear * - s1 s2 s6 s8 s20 s24 s26 s37 s46 s61 s62 s65 s75 s77; omega
       ·clear * - s61 s62; omega
       ·clear * - s61 s62; omega
      ·clear * - s1 s2 s6 s8 s13 s20 s24 s26 s37 s46 s61 s65 s75; omega
   ·rcases s83 with s83 | s83
    ·rcases s65 with s65 | s65 | s65
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s65 s76 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s24 s29 s36 s37 s39 s65 s76 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s18 s19 s20 s29 s36 s37 s39 s46 s65 s76 s83; omega
    ·rcases s74 with s74 | s74 | s74
     ·rcases s73 with s73 | s73 | s73
      ·clear * - s1 s4 s6 s8 s13 s24 s26 s28 s37 s46 s65 s73 s74 s83; omega
      ·rcases s65 with s65 | s65 | s65
       ·clear * - s1 s6 s8 s13 s16 s20 s26 s28 s37 s62 s65 s73 s74 s83; omega
       ·rcases s69 with s69 | s69 | s69 | s69
        ·clear * - s1 s6 s8 s24 s26 s28 s37 s65 s69 s73 s74 s83; omega
        ·clear * - s6 s8 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
        ·clear * - s1 s6 s8 s13 s16 s19 s20 s24 s26 s28 s36 s37 s39 s62 s65 s69 s73 s74 s83 s91; omega
        ·clear * - s1 s20 s24 s28 s37 s65 s69 s73 s74 s83; omega
       ·rcases s69 with s69 | s69 | s69 | s69
        ·clear * - s1 s6 s8 s26 s28 s37 s46 s65 s69 s73 s74 s83; omega
        ·clear * - s6 s8 s20 s28 s37 s46 s65 s69 s73 s74 s83; omega
        ·clear * - s1 s6 s8 s13 s16 s19 s20 s26 s28 s36 s37 s39 s46 s62 s65 s69 s73 s74 s83 s91; omega
        ·rcases s62 with s62 | s62 | s62
         ·rcases s59 with s59 | s59 | s59
          ·clear * - s1 s26 s28 s37 s46 s59 s65 s69 s73 s74 s83; omega
          ·clear * - s0 s1 s16 s20 s26 s28 s32 s36 s37 s39 s43 s59 s62 s65 s69 s73 s74 s83 s86; omega
          ·clear * - s1 s20 s28 s37 s59 s65 s69 s73 s74 s83; omega
         ·clear * - s13 s20 s26 s28 s37 s46 s62 s65 s69 s73 s74 s83; omega
         ·clear * - s0 s1 s20 s26 s28 s32 s36 s37 s39 s46 s59 s62 s65 s69 s73 s74 s83; omega
      ·rcases s39 with s39 | s39
       ·clear * - s1 s4 s6 s8 s13 s20 s24 s36 s37 s39 s46 s65 s73 s74 s91; omega
       ·rcases s61 with s61 | s61 | s61 | s61
        ·rcases s62 with s62 | s62 | s62
         ·clear * - s61 s62; omega
         ·clear * - s0 s4 s6 s8 s13 s19 s20 s26 s32 s36 s39 s59 s62 s73 s74; omega
         ·rcases s54 with s54 | s54 | s54
          ·clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s46 s54 s62 s74 s91; omega
          ·clear * - s0 s1 s6 s8 s19 s20 s21 s32 s36 s39 s43 s44 s46 s54 s61 s62 s74 s77 s86 s91; omega
          ·clear * - s0 s1 s4 s6 s8 s20 s32 s36 s39 s44 s46 s54 s62 s73 s74 s91; omega
        ·clear * - s0 s4 s6 s8 s16 s19 s20 s32 s36 s39 s59 s61 s62 s73 s74 s91; omega
        ·rcases s62 with s62 | s62 | s62
         ·clear * - s0 s4 s6 s8 s16 s19 s20 s21 s32 s36 s39 s54 s59 s61 s62 s73 s74 s91; omega
         ·clear * - s61 s62; omega
         ·clear * - s61 s62; omega
        ·clear * - s0 s1 s4 s6 s8 s19 s20 s32 s36 s39 s44 s46 s61 s73 s74 s91; omega
     ·rcases s62 with s62 | s62 | s62
      ·rcases s61 with s61 | s61 | s61 | s61
       ·clear * - s61 s62; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
       ·clear * - s2 s4 s6 s8 s16 s24 s26 s28 s37 s46 s61 s62 s65 s74 s83; omega
      ·clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
      ·clear * - s2 s4 s6 s8 s13 s24 s26 s28 s37 s46 s62 s65 s74 s83; omega
     ·clear * - s1 s2 s4 s6 s8 s13 s19 s24 s28 s36 s37 s39 s46 s65 s74 s83; omega
 ·rcases s39 with s39 | s39
  ·clear * - s2 s4 s6 s8 s13 s18 s20 s24 s26 s28 s36 s37 s39 s46 s65 s91; omega
  ·clear * - s0 s2 s4 s6 s8 s13 s18 s19 s20 s26 s28 s32 s36 s37 s39 s44 s46 s91; omega
end ProximityPrize.SubmissionBinaryLower.B6407NativePlace.Companion32
end UnitFrame52Even
