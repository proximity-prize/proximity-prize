import ProximityPrize.SubmissionBinaryLower.FarkasCore
import ProximityPrize.SubmissionBinaryLower.AffineZero68
import ProximityPrize.SubmissionBinaryLower.Extra53
set_option linter.all false
set_option Elab.async false
section ProofsLocalPay71PriceProofF3263x65
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp7469ffa97ar0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp7469ffa97ar1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp7469ffa97ar2:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 0)
private noncomputable def lp7469ffa97ar3:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lp7469ffa97ar4:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lp7469ffa97ar5:FQ.R:=.le (.v 1) (.k 0)
private noncomputable def lp7469ffa97ar6:FQ.R:=.le (.sub (.v 0) (.mul (2) (.v 1))) (.mul (4) (.k 0))
private noncomputable def lp7469ffa97ar7:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp7469ffa97ar8:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 1)
private noncomputable def lp7469ffa97ar9:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 2))
private noncomputable def lp7469ffa97ar10:FQ.R:=.le (.k 1) (.v 0)
private noncomputable def lp7469ffa97ar11:FQ.R:=.le (.v 1) (.k 15)
private noncomputable def lp7469ffa97ar12:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 1) (.mul (2) (.v 0)))
private noncomputable def lp7469ffa97ar13:FQ.R:=.le (.add (.k 15) (.k 1)) (.v 1)
private noncomputable def lp7469ffa97ar14:FQ.R:=.le (.sub (.v 1) (.mul (2) (.v 0))) (.mul (4) (.k 3))
private noncomputable def lp7469ffa97ar15:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp7469ffa97ar16:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp7469ffa97ar17:FQ.R:=.eq (.v 1) (.sub (.v 2) (.v 3))
private noncomputable def lp7469ffa97ar18:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 3)
private noncomputable def lp7469ffa97ar19:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 1)
private noncomputable def lp7469ffa97ar20:FQ.R:=.le (.sub (.v 2) (.v 0)) (.mul (2) (.k 7))
private noncomputable def lp7469ffa97ar21:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp7469ffa97ar22:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp7469ffa97ar23:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp7469ffa97ar24:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lp7469ffa97ar25:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp7469ffa97ar26:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lp7469ffa97ar27:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp7469ffa97ar28:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lp7469ffa97ar29:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp7469ffa97ar30:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp7469ffa97ar31:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lp7469ffa97ar32:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp7469ffa97ar33:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp7469ffa97ar34:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp7469ffa97ar35:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp7469ffa97ar36:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp7469ffa97ar37:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp7469ffa97ar38:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp7469ffa97ar39:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp7469ffa97ar40:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7469ffa97ar41:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lp7469ffa97ar42:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp7469ffa97ar43:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp7469ffa97ar44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lp7469ffa97ar45:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lp7469ffa97ar46:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp7469ffa97ar47:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7469ffa97ar48:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 7)) (.v 8))
private noncomputable def lp7469ffa97ar49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (3) (.k 32))
private noncomputable def lp7469ffa97ar50:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 14))
private noncomputable def lp7469ffa97ar51:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp7469ffa97ar52:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp7469ffa97ar53:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp7469ffa97ar54:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lp7469ffa97ar55:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp7469ffa97ar56:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def lp7469ffa97ar57:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp7469ffa97ar58:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp7469ffa97ar59:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp7469ffa97ar60:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp7469ffa97ar61:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lp7469ffa97ar62:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def lp7469ffa97ar63:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp7469ffa97ar64:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (11470642262) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (6027327800) (.v 3))) (.mul (17499697316) (.sub (.v 4) (.v 5)))) (.mul (-23527009116) (.v 6))) (.mul (-1177513021) (.sub (.v 7) (.v 5)))) (.mul (4648632291) (.v 8))) (.mul (838006664) (.v 9))) (.mul (1428356525) (.v 10))) (.mul (100) (.v 11))) (.mul (1126850430) (.v 12))) (.mul (171719119) (.v 13))) (.mul (263027325) (.v 14))) (.k 0)
private noncomputable def lp7469ffa97ar65:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp7469ffa97ar66:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp7469ffa97ar67:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp7469ffa97ar68:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp7469ffa97ar69:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp7469ffa97ar70:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp7469ffa97ar71:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp7469ffa97ar72:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7469ffa97ar73:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp7469ffa97ar74:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp7469ffa97ar75:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp7469ffa97ar76:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp7469ffa97ar77:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp7469ffa97ar78:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp7469ffa97ar79:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lp7469ffa97ar80:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def lp7469ffa97ar81:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp7469ffa97ar82:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7469ffa97ar83:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp7469ffa97ar84:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp7469ffa97ar85:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp7469ffa97ar86:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp7469ffa97ar87:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp7469ffa97ar88:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp7469ffa97ar89:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 2)))
private noncomputable def lp7469ffa97ar90:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7469ffa97ar91:FQ.R:=.le (.mul (32) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7469ffa97ar92:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def lp7469ffa97ar93:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp7469ffa97ar94:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp7469ffa97ar95:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp7469ffa97ar96:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp7469ffa97ar97:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp7469ffa97ar98:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp7469ffa97ar99:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp7469ffa97ar100:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp7469ffa97ar101:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp7469ffa97ar102:FQ.R:=.le (.mul (4) (.add (.k 2) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp7469ffa97ar103:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp7469ffa97ar104:FQ.R:=.le (.mul (4) (.add (.k 3) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp7469ffa97ar105:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp7469ffa97ar106:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp7469ffa97ar107:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp7469ffa97ar108:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp7469ffa97ar109:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp7469ffa97ar110:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp7469ffa97ar111:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp7469ffa97ar112:FQ.R:=.le (.k 32) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7469ffa97ar113:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp7469ffa97ar114:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp7469ffa97ar115:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp7469ffa97ar116:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp7469ffa97ar117:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp7469ffa97ar118:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp7469ffa97ar119:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp7469ffa97ar120:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar121:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp7469ffa97ar122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp7469ffa97ar123:FQ.R:=.le (.v 15) (.k 10)
private noncomputable def lp7469ffa97ar124:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp7469ffa97ar125:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 15)
private noncomputable def lp7469ffa97ar126:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp7469ffa97ar127:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp7469ffa97ar128:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp7469ffa97ar129:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp7469ffa97ar130:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp7469ffa97ar131:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar132:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp7469ffa97ar133:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp7469ffa97ar134:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp7469ffa97ar135:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp7469ffa97ar136:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp7469ffa97ar137:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp7469ffa97ar138:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp7469ffa97ar139:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar140:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar141:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar142:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp7469ffa97ar143:FQ.R:=.le (.v 7) (.neg (.k 1))
private noncomputable def lp7469ffa97ar144:FQ.R:=.le (.add (.sub (.v 15) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp7469ffa97ar145:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp7469ffa97ar146:FQ.R:=.le (.v 10) (.k 10)
private noncomputable def lp7469ffa97ar147:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 3))
private noncomputable def lp7469ffa97ar148:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (11470642262) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (6027327800) (.v 3))) (.mul (17499697316) (.sub (.v 4) (.v 5)))) (.mul (-23527009116) (.v 6))) (.mul (-1177513021) (.sub (.v 7) (.v 5)))) (.mul (4648632291) (.v 8))) (.mul (18453950441) (.v 6))) (.mul (838006664) (.v 9))) (.mul (1428356525) (.v 10))) (.mul (-12913372829) (.v 11))) (.mul (100) (.v 12))) (.mul (1126850430) (.v 13))) (.mul (171719119) (.v 14))) (.mul (263027325) (.v 15))) (.k 0)
private noncomputable def lp7469ffa97ar149:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lp7469ffa97ar150:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lp7469ffa97ar151:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp7469ffa97ar152:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def lp7469ffa97ar153:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def lp7469ffa97ar154:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp7469ffa97ar155:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 15)
private noncomputable def lp7469ffa97ar156:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp7469ffa97ar157:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7469ffa97ar158:FQ.R:=.le (.mul (-15) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar159:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp7469ffa97ar160:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp7469ffa97ar161:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def lp7469ffa97ar162:FQ.R:=.le (.mul (2) (.k 32)) (.v 13)
private noncomputable def lp7469ffa97ar163:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def lp7469ffa97ar164:FQ.R:=.le (.mul (6) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar165:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 7))
private noncomputable def lp7469ffa97ar166:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 7)
private noncomputable def lp7469ffa97ar167:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7469ffa97ar168:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp7469ffa97ar169:FQ.R:=.le (.v 3) (.k 4)
private noncomputable def lp7469ffa97ar170:FQ.R:=.le (.add (.k 2) (.k 1)) (.v 10)
private noncomputable def lp7469ffa97ar171:FQ.R:=.le (.add (.k 4) (.k 1)) (.v 3)
private noncomputable def lp7469ffa97ar172:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp7469ffa97ar173:FQ.R:=.le (.mul (4) (.k 32)) (.v 13)
private noncomputable def lp7469ffa97ar174:FQ.R:=.le (.mul (3) (.k 32)) (.v 14)
private noncomputable def lp7469ffa97ar175:FQ.R:=.le (.mul (30) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar176:FQ.R:=.le (.k 2) (.v 4)
private noncomputable def lp7469ffa97ar177:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lp7469ffa97ar178:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar179:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lp7469ffa97ar180:FQ.R:=.le (.v 15) (.add (.k 1) (.sub (.v 15) (.v 16)))
private noncomputable def lp7469ffa97ar181:FQ.R:=.le (.sub (.v 15) (.v 16)) (.mul (2) (.k 0))
private noncomputable def lp7469ffa97ar182:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def lp7469ffa97ar183:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp7469ffa97ar184:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp7469ffa97ar185:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp7469ffa97ar186:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp7469ffa97ar187:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp7469ffa97ar188:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lp7469ffa97ar189:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp7469ffa97ar190:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def lp7469ffa97ar191:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lp7469ffa97ar192:FQ.R:=.le (.mul (-10) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar193:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp7469ffa97ar194:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lp7469ffa97ar195:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar196:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lp7469ffa97ar197:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def lp7469ffa97ar198:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp7469ffa97ar199:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def lp7469ffa97ar200:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lp7469ffa97ar201:FQ.R:=.le (.mul (2) (.k 32)) (.v 11)
private noncomputable def lp7469ffa97ar202:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp7469ffa97ar203:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp7469ffa97ar204:FQ.R:=.eq (.v 11) (.mul (3) (.k 32))
private noncomputable def lp7469ffa97ar205:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp7469ffa97ar206:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 32))
private noncomputable def lp7469ffa97ar207:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp7469ffa97ar208:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp7469ffa97ar209:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lp7469ffa97ar210:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp7469ffa97ar211:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp7469ffa97ar212:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp7469ffa97ar213:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lp7469ffa97ar214:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar215:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lp7469ffa97ar216:FQ.R:=.le (.mul (-13) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar217:FQ.R:=.le (.v 3) (.k 17)
private noncomputable def lp7469ffa97ar218:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 14))
private noncomputable def lp7469ffa97ar219:FQ.R:=.le (.add (.k 17) (.k 1)) (.v 3)
private noncomputable def lp7469ffa97ar220:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7469ffa97ar221:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lp7469ffa97ar222:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp7469ffa97ar223:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp7469ffa97ar224:FQ.R:=.eq (.v 16) (.k 1)
private noncomputable def lp7469ffa97ar225:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp7469ffa97ar226:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp7469ffa97ar227:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp7469ffa97ar228:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lp7469ffa97ar229:FQ.R:=.le (.mul (-12) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar230:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp7469ffa97ar231:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar232:FQ.R:=.le (.v 9) (.k 53)
private noncomputable def lp7469ffa97ar233:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def lp7469ffa97ar234:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp7469ffa97ar235:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp7469ffa97ar236:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp7469ffa97ar237:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp7469ffa97ar238:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp7469ffa97ar239:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7469ffa97ar240:FQ.R:=.le (.mul (-9) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar241:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp7469ffa97ar242:FQ.R:=.eq (.v 11) (.mul (2) (.k 32))
private noncomputable def lp7469ffa97ar243:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def lp7469ffa97ar244:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lp7469ffa97ar245:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def lp7469ffa97ar246:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp7469ffa97ar247:FQ.R:=.le (.v 17) (.mul (2) (.k 32))
private noncomputable def lp7469ffa97ar248:FQ.R:=.le (.v 17) (.mul (3) (.k 32))
private noncomputable def lp7469ffa97ar249:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 17)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp7469ffa97ar250:FQ.R:=.le (.v 10) (.k 2)
private noncomputable def lp7469ffa97ar251:FQ.R:=.le (.k 3) (.v 17)
private noncomputable def lp7469ffa97ar252:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 17)
private noncomputable def lp7469ffa97ar253:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def lp7469ffa97ar254:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lp7469ffa97ar255:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp7469ffa97ac0:List FQ.C:=[⟨[lp7469ffa97ar0,lp7469ffa97ar1],[1,1]⟩,⟨[lp7469ffa97ar1,lp7469ffa97ar0],[1,1]⟩,⟨[lp7469ffa97ar2,lp7469ffa97ar1],[1,1]⟩,⟨[lp7469ffa97ar3,lp7469ffa97ar4],[1,1]⟩]
private theorem lp7469ffa97ak0:FQ.allOk 1 lp7469ffa97ac0=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac1:List FQ.C:=[⟨[lp7469ffa97ar0,lp7469ffa97ar5,lp7469ffa97ar6],[1,2,1]⟩,⟨[lp7469ffa97ar7,lp7469ffa97ar8,lp7469ffa97ar9],[2,1,1]⟩,⟨[lp7469ffa97ar10,lp7469ffa97ar11,lp7469ffa97ar12],[2,1,1]⟩,⟨[lp7469ffa97ar7,lp7469ffa97ar13,lp7469ffa97ar14],[2,1,1]⟩]
private theorem lp7469ffa97ak1:FQ.allOk 2 lp7469ffa97ac1=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac2:List FQ.C:=[⟨[lp7469ffa97ar15,lp7469ffa97ar16],[1,1]⟩]
private theorem lp7469ffa97ak2:FQ.allOk 3 lp7469ffa97ac2=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac3:List FQ.C:=[⟨[lp7469ffa97ar7,lp7469ffa97ar17,lp7469ffa97ar18,lp7469ffa97ar19,lp7469ffa97ar20],[1,1,1,1,1]⟩]
private theorem lp7469ffa97ak3:FQ.allOk 4 lp7469ffa97ac3=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac4:List FQ.C:=[⟨[lp7469ffa97ar21,lp7469ffa97ar22,lp7469ffa97ar23,lp7469ffa97ar24,lp7469ffa97ar25],[4,4,4,1,4]⟩,⟨[lp7469ffa97ar7,lp7469ffa97ar26,lp7469ffa97ar27,lp7469ffa97ar28,lp7469ffa97ar29,lp7469ffa97ar30,lp7469ffa97ar31],[10,12,-6,1,-6,2,10]⟩,⟨[lp7469ffa97ar7,lp7469ffa97ar32,lp7469ffa97ar33,lp7469ffa97ar34,lp7469ffa97ar35,lp7469ffa97ar36],[2,1,1,1,-3,1]⟩]
private theorem lp7469ffa97ak4:FQ.allOk 6 lp7469ffa97ac4=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac5:List FQ.C:=[⟨[lp7469ffa97ar21,lp7469ffa97ar37,lp7469ffa97ar38,lp7469ffa97ar39,lp7469ffa97ar40,lp7469ffa97ar41,lp7469ffa97ar42,lp7469ffa97ar43,lp7469ffa97ar44],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp7469ffa97ar21,lp7469ffa97ar37,lp7469ffa97ar38,lp7469ffa97ar39,lp7469ffa97ar40,lp7469ffa97ar41,lp7469ffa97ar42,lp7469ffa97ar43,lp7469ffa97ar45],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp7469ffa97ak5:FQ.allOk 8 lp7469ffa97ac5=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac6:List FQ.C:=[⟨[lp7469ffa97ar7,lp7469ffa97ar32,lp7469ffa97ar46,lp7469ffa97ar39,lp7469ffa97ar47,lp7469ffa97ar41,lp7469ffa97ar48,lp7469ffa97ar49,lp7469ffa97ar50,lp7469ffa97ar51],[10,14,6,2,2,12,-6,1,10,6]⟩,⟨[lp7469ffa97ar7,lp7469ffa97ar32,lp7469ffa97ar46,lp7469ffa97ar39,lp7469ffa97ar52,lp7469ffa97ar53,lp7469ffa97ar54,lp7469ffa97ar55,lp7469ffa97ar56,lp7469ffa97ar57],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp7469ffa97ar21,lp7469ffa97ar32,lp7469ffa97ar38,lp7469ffa97ar58,lp7469ffa97ar41,lp7469ffa97ar59,lp7469ffa97ar60,lp7469ffa97ar61,lp7469ffa97ar62,lp7469ffa97ar63],[14,6,2,2,12,6,-6,1,16,6]⟩]
private theorem lp7469ffa97ak6:FQ.allOk 9 lp7469ffa97ac6=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac7:List FQ.C:=[⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar38,lp7469ffa97ar66,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar72,lp7469ffa97ar73,lp7469ffa97ar74,lp7469ffa97ar75,lp7469ffa97ar76,lp7469ffa97ar77,lp7469ffa97ar78],[1,4648632291,8522418350,3200,18529360738,100,838006664,1428356525,12056389254,4265801441,12056386054,7204821621,-6027315000,1126850430,171719119,263027325]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar85,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar88,lp7469ffa97ar89],[2,9297264582,2253700860,343438238,22941252524,32255494262,4803227214,200,1676013328,16322184295,24112765708,37447595804,526054650,16674319436,13465471245,2963247508]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar88,lp7469ffa97ar90,lp7469ffa97ar91,lp7469ffa97ar92],[2,9297264582,2253700860,343438238,13334830096,32255494262,4803227214,200,1676013328,16322184295,526054650,40787085144,13465471245,47054018232,6398651443,9606422428]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar21,lp7469ffa97ar93,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar88,lp7469ffa97ar90,lp7469ffa97ar91,lp7469ffa97ar94],[2,9297264582,2253700860,343438238,22941252524,32000,37058721476,200,1676013328,16322184295,526054650,59999994000,13465471245,47054018232,8800257050,14409649642]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar88,lp7469ffa97ar96],[2,9297264582,2253700860,343438238,22941252524,58220872172,13531696360,23527025116,200,1676013328,16322184295,24112765708,2963247508,526054650,13465471245,56171393706]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar84,lp7469ffa97ar85,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar97,lp7469ffa97ar98,lp7469ffa97ar89],[1,4648632291,1126850430,171719119,11470626262,16127747131,2401613607,100,838006664,12056382854,18723797902,263027325,8337159718,13465471245,1428356525,1481623754]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar97,lp7469ffa97ar90,lp7469ffa97ar98,lp7469ffa97ar91],[2,9297264582,2253700860,343438238,9606422428,13334830096,32255494262,4803227214,200,1676013328,526054650,40787085144,26930942490,37447595804,2856713050,6398651443]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar99,lp7469ffa97ar84,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar100,lp7469ffa97ar101,lp7469ffa97ar102],[1,4648632291,1126850430,171719119,11470626262,18529360738,100,838006664,23527025116,12056382854,1481623754,263027325,17943614146,10061553871,16322184295,1428356525]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar99,lp7469ffa97ar84,lp7469ffa97ar85,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar104,lp7469ffa97ar89],[1,4648632291,1126850430,171719119,11470626262,18529360738,100,838006664,6260630424,7204840821,12056382854,16322184295,263027325,17943614146,1428356525,1481623754]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar99,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar90,lp7469ffa97ar104,lp7469ffa97ar91],[4,18594529164,4507401720,686876476,28819299284,17063205764,74117442952,400,3352026656,25042521696,28819363284,1052109300,119999988000,65288737180,5713426100,10395689279]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar105,lp7469ffa97ar106,lp7469ffa97ar97,lp7469ffa97ar107,lp7469ffa97ar101],[1,4648632291,1126850430,171719119,11470642262,18529360738,100,838006664,1428356525,1481623754,263027325,29999997000,11763512558,16322184295,23527009116,28085696853]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar108,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar105,lp7469ffa97ar97,lp7469ffa97ar107,lp7469ffa97ar109],[1,4648632291,1126850430,171719119,4265801441,18529360738,100,838006664,1428356525,7204840821,1481623754,263027325,-731868937,16322184295,23527009116,16322184295]⟩]
private theorem lp7469ffa97ak7:FQ.allOk 15 lp7469ffa97ac7=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac8:List FQ.C:=[⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar74,lp7469ffa97ar110,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar114],[4,18594529164,4507401720,686876476,53855447142,74117442952,400,1923670131,51005171930,77072536,51005171930,35884009373,7141782625,64353180161,10841909350,1052109300,1428356525]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar117,lp7469ffa97ar88,lp7469ffa97ar118],[4,18594529164,4507401720,686876476,2811944187658,3012818917864,74117442952,400,573201025154,3352026656,32644368590,2836349134056,259631831561,1052109300,69703090066,26930942490,642904115220]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar73,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar119,lp7469ffa97ar120,lp7469ffa97ar121],[2,9297264582,2253700860,343438238,8967842544,38157465827,37058721476,200,2856713050,53083601234,42863984912,21265271196,6659238690,526054650,21712405143,838006664,51804876926]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar122,lp7469ffa97ar123],[2,9297264582,2253700860,343438238,110903324391,103986963625,37058721476,200,7942117655,16322184295,51366927941,64690081482,6659238690,526054650,13465471245,838006664,437948985]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar122,lp7469ffa97ar125],[2,9297264582,2253700860,343438238,2766535537,3023657613,37058721476,200,14601356345,1331847738,16322184295,13715229140,24734649342,526054650,13465471245,172082795,12880528395]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar126],[2,9297264582,2253700860,343438238,9255996610,54144512770,51804876926,15884235310,37058721476,200,8380066640,16322184295,31169814922,6659238690,526054650,13465471245,838006664]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar119,lp7469ffa97ar127],[2,9297264582,2253700860,343438238,34396196530,70904646050,51804876926,3314135350,37058721476,200,16322184295,39549881562,6659238690,526054650,13465471245,12570099960,838006664]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar128],[6,27891793746,6761102580,1030314714,36148056470,162433538310,155414630778,47652705930,111176164428,600,16760133280,48966552885,93509444766,19977716070,1578163950,40396413735,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar129],[6,27891793746,6761102580,1030314714,52908189750,195953804870,155414630778,47652705930,111176164428,600,8380066640,48966552885,110269578046,19977716070,1578163950,40396413735,209501666]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar130,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar131,lp7469ffa97ar132,lp7469ffa97ar121],[80,371890583280,90148034400,13737529520,2004489218855,1482348859040,8000,114268522000,228326705535,674538750980,443190781800,990156747290,266369547600,21042186000,32345040741,1175225819,982103480420]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar131,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,432664572939,403685282920,148234885904,800,35272062500,65288737180,205467711764,251753142168,26636954760,2104218600,53861884980,87589797,3264436859]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar133,lp7469ffa97ar126],[40,185945291640,45074017200,6868764760,523923268410,391582610070,741174429520,4000,479299482020,88643440550,724399389300,237800245350,133184773800,10521093000,31509179550,15584907461,1175225819]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar131,lp7469ffa97ar127],[2,9297264582,2253700860,343438238,7160979950,45764446130,43424810286,24264301950,37058721476,200,16322184295,31169814922,6659238690,526054650,13465471245,419003332,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar128],[6,27891793746,6761102580,1030314714,110345918093,35360030319,111176164428,600,16760133280,36673877274,155414630778,12292675611,93509444766,19977716070,1578163950,28103738124,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar129],[6,27891793746,6761102580,1030314714,110345918093,35360030319,111176164428,600,8380066640,36673877274,155414630778,12292675611,110269578046,19977716070,1578163950,28103738124,209501666]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar131,lp7469ffa97ar134,lp7469ffa97ar135,lp7469ffa97ar121],[40,185945291640,45074017200,6868764760,1110531833100,741174429520,4000,57134261000,302012600920,245099907280,477449986360,133184773800,10521093000,11370941096,4213966365,1175225819,479299482020]⟩]
private theorem lp7469ffa97ak8:FQ.allOk 16 lp7469ffa97ac8=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac9:List FQ.C:=[⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar131,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,230821931479,148234885904,800,35272062500,65288737180,205467711764,49910500708,201842641460,26636954760,2104218600,53861884980,87589797,3264436859]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar131,lp7469ffa97ar136],[2,9297264582,2253700860,343438238,7160979950,45764446130,43424810286,24264301950,37058721476,200,16322184295,31169814922,6659238690,526054650,13465471245,419003332,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar130,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar131,lp7469ffa97ar137,lp7469ffa97ar121],[240,1115671749840,270444103200,41212588560,6031096043850,4447046577120,24000,342805566000,596838180180,1788571089140,1494103960060,2852947659970,799108642800,63126558000,93509444766,1175225819,2852292375740]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar138],[6,27891793746,6761102580,1030314714,52908189750,195953804870,155414630778,47652705930,111176164428,600,8380066640,48966552885,110269578046,19977716070,1578163950,40396413735,209501666]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar119,lp7469ffa97ar139],[2,9297264582,2253700860,343438238,70904646050,48490773576,3314135350,37058721476,200,16322184295,3314103350,39549881562,6659238690,526054650,13465471245,12570099960,838006664]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar140,lp7469ffa97ar132,lp7469ffa97ar121],[40,185945291640,45074017200,6868764760,74516051555,1385949968370,741174429520,4000,57134261000,660719782900,5961785960,656803577350,133184773800,10521093000,10781680247,5978453033,922318950090]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar140,lp7469ffa97ar122],[4,18594529164,4507401720,686876476,207354332277,188704171910,74117442952,400,22891419070,32644368590,102733855882,118869387324,13318477380,1052109300,26930942490,87589797,1588423531]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar126],[2,9297264582,2253700860,343438238,61060873536,54144512770,15884235310,37058721476,200,8380066640,16322184295,51804876926,31169814922,6659238690,526054650,13465471245,838006664]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar140,lp7469ffa97ar127],[2,9297264582,2253700860,343438238,21826096570,64048227890,49519404206,15884235310,37058721476,200,16322184295,37264408842,6659238690,526054650,13465471245,228547272,609459392]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar73,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar128],[6,27891793746,6761102580,1030314714,83800762400,257738950170,155414630778,111176164428,600,16760133280,7256292195,1313846955,47652705930,93509444766,19977716070,1578163950,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar134,lp7469ffa97ar135,lp7469ffa97ar121],[40,185945291640,45074017200,6868764760,284273527400,1110531833100,741174429520,4000,57134261000,302012600920,245099907280,477449986360,133184773800,10521093000,15584907461,1175225819,479299482020]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar134,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,434854317864,403685282920,148234885904,800,35272062500,65288737180,205467711764,251753142168,26636954760,2104218600,53861884980,87589797,3264436859]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar133,lp7469ffa97ar126],[8,37189058328,9014803440,1373752952,124018084980,188707514484,82048934460,148234885904,800,52032259780,65288737180,87655273248,26636954760,2104218600,53861884980,925599661,2426426995]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar140,lp7469ffa97ar136],[2,9297264582,2253700860,343438238,21826096570,64048227890,49519404206,15884235310,37058721476,200,16322184295,37264408842,6659238690,526054650,13465471245,228547272,609459392]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar140,lp7469ffa97ar137,lp7469ffa97ar121],[160,743781166560,180296068800,27475059040,537202327540,4886170039850,2964697718080,16000,228537044000,1088481343020,562766362240,1850015415110,532739095200,42084372000,31169814922,5978453033,2732723315080]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar137,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,228218742140,407188874800,207219507704,148234885904,800,32936334580,65288737180,251753142168,26636954760,2104218600,53861884980,29196599,3176847062]⟩]
private theorem lp7469ffa97ak9:FQ.allOk 16 lp7469ffa97ac9=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac10:List FQ.C:=[⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar128],[6,27891793746,6761102580,1030314714,90137425370,155414630778,47652705930,111176164428,600,16760133280,48966552885,57361388296,36148056470,19977716070,1578163950,40396413735,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar130,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar141,lp7469ffa97ar132,lp7469ffa97ar121],[100,464863229100,112685043000,17171911900,3839844454135,1852936073800,10000,142835652500,2389275435,1328349049840,230538069840,1480283739670,332961934500,26302732500,32345040741,9555292459,2359705776460]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar141,lp7469ffa97ar122],[4,18594529164,4507401720,686876476,209982026187,193083661760,74117442952,400,22015521100,32644368590,103609753852,120621183264,13318477380,1052109300,26930942490,87589797,1588423531]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar133,lp7469ffa97ar126],[40,185945291640,45074017200,6868764760,400952241780,724399389300,191106489180,741174429520,4000,479299482020,57134261000,223665360680,438276366240,133184773800,10521093000,15584907461,1175225819]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar141,lp7469ffa97ar127],[10,46486322910,11268504300,1717191190,374439917460,354523230250,79421176550,185293607380,1000,81610921475,259024384630,197749407810,33296193450,2630273250,67327356225,1257009996,2933023324]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar128],[6,27891793746,6761102580,1030314714,191562687248,162433538310,47652705930,111176164428,600,16760133280,48966552885,155414630778,93509444766,19977716070,1578163950,40396413735,419003332]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar73,lp7469ffa97ar74,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar129],[6,27891793746,6761102580,1030314714,90137425370,155414630778,111176164428,600,8380066640,7256292195,1313846955,47652705930,9708682366,100560895680,19977716070,1578163950,209501666]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar141,lp7469ffa97ar135,lp7469ffa97ar121],[60,278917937460,67611025800,10303147140,36787604575,2133344973480,1111761644280,6000,85701391500,453018901380,367649860920,716174979540,199777160700,15781639500,15584907461,9555292459,1186496446860]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar134,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,27543964640,205467711764,148234885904,800,35272062500,65288737180,49910500708,201842641460,26636954760,2104218600,53861884980,87589797,3264436859]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar141,lp7469ffa97ar127],[10,46486322910,11268504300,1717191190,115415532830,354523230250,259024384630,79421176550,185293607380,1000,81610921475,197749407810,33296193450,2630273250,67327356225,1257009996,2933023324]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar141,lp7469ffa97ar136],[10,46486322910,11268504300,1717191190,115415532830,354523230250,259024384630,79421176550,185293607380,1000,81610921475,197749407810,33296193450,2630273250,67327356225,1257009996,2933023324]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar141,lp7469ffa97ar137,lp7469ffa97ar121],[360,1673507624760,405666154800,61818882840,507384401220,12513411067110,6670569865680,36000,514208349000,2527007559100,1889620613480,4201496952650,1198662964200,94689837000,93509444766,9555292459,6927872831980]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar137,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,435438249844,407188874800,148234885904,800,32936334580,65288737180,207219507704,251753142168,26636954760,2104218600,53861884980,29196599,3176847062]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar71,lp7469ffa97ar84,lp7469ffa97ar73,lp7469ffa97ar110,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar142,lp7469ffa97ar114],[4,18594529164,4507401720,686876476,41721202457,46192582883,74117442952,400,12531769310,51991666334,31768470620,16760133280,119473890844,17254143120,1052109300,641223377,1428356525]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar142,lp7469ffa97ar88,lp7469ffa97ar118],[12,55783587492,13522205160,2060629428,51390097236,145826085124,95305411860,222352328856,1200,237299289372,97933105770,265563976112,95090221163,3156327900,3352026656,80792827470,287579689212]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar74,lp7469ffa97ar111,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar122,lp7469ffa97ar125],[4,18594529164,4507401720,686876476,3280779689,74117442952,400,29202712690,2663695476,32644368590,33477773506,46702763147,2766535537,1052109300,26930942490,344165590,25761056790]⟩]
private theorem lp7469ffa97ak10:FQ.allOk 16 lp7469ffa97ac10=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac11:List FQ.C:=[⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar133,lp7469ffa97ar126],[40,185945291640,45074017200,6868764760,191106489180,783165220140,724399389300,741174429520,4000,479299482020,57134261000,605878339040,629382855420,133184773800,10521093000,15584907461,1175225819]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar115,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar116,lp7469ffa97ar83,lp7469ffa97ar74,lp7469ffa97ar111,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar88,lp7469ffa97ar131,lp7469ffa97ar122],[8,37189058328,9014803440,1373752952,25354219715,205467711764,148234885904,800,35272062500,65288737180,49910500708,201842641460,26636954760,2104218600,53861884980,87589797,3264436859]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar73,lp7469ffa97ar112,lp7469ffa97ar113,lp7469ffa97ar142,lp7469ffa97ar131,lp7469ffa97ar143],[1,4648632291,1126850430,171719119,26324043904,12412547662,5761311815,18529360738,100,1428356525,27589308947,21955746621,2282111015,263027325,209501666,104750833,17679924121]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar88,lp7469ffa97ar144,lp7469ffa97ar119],[2,9297264582,2253700860,343438238,47054018232,13334830096,32255494262,4803227214,200,1676013328,16322184295,12325146459,526054650,40787085144,13465471245,74895191608,37447595804]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar88,lp7469ffa97ar144,lp7469ffa97ar119,lp7469ffa97ar140],[6,27891793746,6761102580,1030314714,29487338800,43783893624,80006349506,31169814922,600,48966552885,99104615936,53735572657,1578163950,40396413735,358766641064,78822520852,2514019992]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar68,lp7469ffa97ar83,lp7469ffa97ar84,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar88,lp7469ffa97ar144,lp7469ffa97ar119,lp7469ffa97ar141],[2,9297264582,2253700860,343438238,4242401840,31354764488,23875427622,13183293854,200,16322184295,38621583072,18610196439,526054650,13465471245,116795524808,29067529164,838006664]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar99,lp7469ffa97ar84,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar114,lp7469ffa97ar100,lp7469ffa97ar145,lp7469ffa97ar146,lp7469ffa97ar94],[1,4648632291,1126850430,171719119,13984646254,18529360738,100,57047291676,5352329542,1481623754,263027325,24647667458,838006664,49105174021,4190033320,1923670131,437948985]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar99,lp7469ffa97ar84,lp7469ffa97ar95,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar114,lp7469ffa97ar100,lp7469ffa97ar145,lp7469ffa97ar96],[4,18594529164,4507401720,686876476,50167574623,74117442952,400,1923670131,151242361464,36798679216,5926495016,1052109300,83201308784,1428356525,100237189534,7141782625,36721606680]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar103,lp7469ffa97ar84,lp7469ffa97ar85,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar114,lp7469ffa97ar145,lp7469ffa97ar143,lp7469ffa97ar147,lp7469ffa97ar89],[1,4648632291,1126850430,171719119,13984646254,18529360738,100,11789457917,5352329542,57047291676,263027325,24647667458,838006664,4190033320,57485240661,1923670131,1481623754]⟩,⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar103,lp7469ffa97ar85,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar114,lp7469ffa97ar145,lp7469ffa97ar90,lp7469ffa97ar143,lp7469ffa97ar147,lp7469ffa97ar91],[1,4648632291,1126850430,171719119,13984646254,18529360738,100,11789457917,37710315880,263027325,29999997000,838006664,4190033320,19336975796,57485240661,1923670131,3352620195]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar154,lp7469ffa97ar95,lp7469ffa97ar155,lp7469ffa97ar88,lp7469ffa97ar156],[2,2253700860,343438238,34258883058,32255494262,4803227214,200,1676013328,7985024577,16674319436,9297264582,58365710532,24112765708,12325146459,526054650,5128311527,37447595804]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar157,lp7469ffa97ar158,lp7469ffa97ar159],[2,2253700860,343438238,10146117350,24112765708,32255494262,4803227214,200,1676013328,10256623054,2856713050,16674319436,9297264582,58365710532,612050293,526054650,37447595804]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar160,lp7469ffa97ar161,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar88,lp7469ffa97ar165,lp7469ffa97ar166],[2,9297264582,37209510070,139411050332,51176158428,37058721476,200,1676013328,16322184295,62062787352,25826745658,2253700860,343438238,526054650,13465471245,27063392720,96766482786]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar154,lp7469ffa97ar160,lp7469ffa97ar161,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar88,lp7469ffa97ar167],[1,4648632291,20318154275,16127747131,2401613607,100,838006664,4789690475,6742803345,13650739227,-1224100586,12913372829,1126850430,171719119,263027325,3361333950,18723797902]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar160,lp7469ffa97ar161,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar168,lp7469ffa97ar166,lp7469ffa97ar169],[1,4648632291,5073058675,69705525166,25588079214,18529360738,100,838006664,16322184295,17499697316,12913372829,1126850430,171719119,263027325,1428356525,34851545033,13531696360]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar154,lp7469ffa97ar160,lp7469ffa97ar161,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar168,lp7469ffa97ar166,lp7469ffa97ar167],[4,18594529164,13665095170,44192834249,29924608703,400,3352026656,65288737180,13966648358,35739906206,51653491316,4507401720,686876476,1052109300,5713426100,60954462825,34258883058]⟩]
private theorem lp7469ffa97ak11:FQ.allOk 16 lp7469ffa97ac11=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac12:List FQ.C:=[⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar151,lp7469ffa97ar160,lp7469ffa97ar161,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar170,lp7469ffa97ar166,lp7469ffa97ar171],[1,4648632291,5073058675,12794039607,5735321131,100,838006664,9263471819,7058712476,17499697316,12913372829,1126850430,171719119,263027325,1428356525,22057505426,12056382854]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar130,lp7469ffa97ar99,lp7469ffa97ar172,lp7469ffa97ar154,lp7469ffa97ar161,lp7469ffa97ar173,lp7469ffa97ar174,lp7469ffa97ar175,lp7469ffa97ar87],[2,9297264582,10440141132,34703695434,2355026042,200,1676013328,2856713050,11909370963,7344603516,12649882537,1763253613,25826745658,2253700860,343438238,526054650,48816636219]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar160,lp7469ffa97ar161,lp7469ffa97ar173,lp7469ffa97ar174,lp7469ffa97ar175,lp7469ffa97ar105,lp7469ffa97ar97,lp7469ffa97ar176],[1,4648632291,5073058675,6667415048,16127747131,2401613607,100,838006664,1428356525,-1224100586,12913372829,1126850430,171719119,263027325,20393542572,16322184295,18723797902]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar161,lp7469ffa97ar177,lp7469ffa97ar78,lp7469ffa97ar178,lp7469ffa97ar179,lp7469ffa97ar87,lp7469ffa97ar97],[2,9297264582,2253700860,10146117350,13334830096,32255494262,4803227214,200,1676013328,2856713050,25826745658,-612050293,343438238,526054650,37447595804,40787085144,32644368590]⟩]
private theorem lp7469ffa97ak12:FQ.allOk 16 lp7469ffa97ac12=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac13:List FQ.C:=[⟨[lp7469ffa97ar64,lp7469ffa97ar65,lp7469ffa97ar79,lp7469ffa97ar80,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar68,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar180,lp7469ffa97ar86,lp7469ffa97ar87,lp7469ffa97ar88,lp7469ffa97ar91,lp7469ffa97ar118,lp7469ffa97ar181,lp7469ffa97ar182],[4,18594529164,4507401720,686876476,94108036464,45882569048,74117442952,400,3352026656,32644368590,28819363284,1052109300,119999988000,26930942490,24805370921,28819363284,28819363284,122927463748]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar154,lp7469ffa97ar155,lp7469ffa97ar159,lp7469ffa97ar185],[5,5634252150,858595595,47255298987,9503412954,67841432769,24805370921,500,4190033320,7141782625,5054565637,28888495704,23243161455,94725064786,21890005612,1315136625,29632475080,38391908658]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar154,lp7469ffa97ar95,lp7469ffa97ar155,lp7469ffa97ar185],[10,11268504300,1717191190,58951627878,66418786036,123829875506,61463731874,1000,8380066640,1558645839,12724919411,45924001376,46486322910,142038169444,8221041128,14816237540,2630273250,112342787412]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar155,lp7469ffa97ar168,lp7469ffa97ar87,lp7469ffa97ar159,lp7469ffa97ar185],[15,16902756450,2575786785,76095880125,65670016836,33564804499,203524298307,74416112763,1500,12570099960,81610921475,69729484365,284175194358,3945409875,21425347875,5054565637,88897425240,115175725974]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar95,lp7469ffa97ar155,lp7469ffa97ar186,lp7469ffa97ar156],[4,4507401720,686876476,13150452075,76634813553,36798679216,35943858024,38173584928,400,1923670131,29579824055,7141782625,18594529164,116731421064,24650292918,1052109300,1428356525,74895191608]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar153,lp7469ffa97ar95,lp7469ffa97ar155,lp7469ffa97ar168,lp7469ffa97ar185],[15,16902756450,2575786785,76095880125,12724919411,12331561692,86903259643,185744813259,92195597811,1500,12570099960,81610921475,69729484365,213057254166,22224356310,3945409875,21425347875,168514181118]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar151,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar154,lp7469ffa97ar187,lp7469ffa97ar188,lp7469ffa97ar158,lp7469ffa97ar189],[1,1126850430,171719119,11441363444,15515696838,717444510,100,838006664,1428356525,1593629271,5518702759,4132370269,4648632291,8294268372,2296219390,11071107657,263027325,4132370269]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar77,lp7469ffa97ar190,lp7469ffa97ar191,lp7469ffa97ar192,lp7469ffa97ar193],[1,4648632291,5073058675,12056382854,16127747131,2401613607,100,838006664,5128311527,1428356525,8337159718,24534222975,-1224100586,1126850430,171719119,9361898951,263027325,9361898951]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar194,lp7469ffa97ar162,lp7469ffa97ar78,lp7469ffa97ar195,lp7469ffa97ar193],[1,4648632291,5073058675,12056382854,16127747131,2401613607,100,838006664,5128311527,1428356525,8337159718,24534222975,-1224100586,9361898951,1126850430,171719119,263027325,9361898951]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar196,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar193,lp7469ffa97ar88,lp7469ffa97ar165,lp7469ffa97ar197],[2,9297264582,46033345642,59999994000,37058721476,200,1676013328,16322184295,140055811390,-12054655600,41470639262,2253700860,343438238,526054650,41470639262,13465471245,35887228292,14409681642]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar196,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar193,lp7469ffa97ar168,lp7469ffa97ar97,lp7469ffa97ar87],[1,4648632291,5073058675,12056382854,16127747131,2401613607,100,838006664,24534222975,-1224100586,9361898951,1126850430,171719119,263027325,9361898951,1428356525,16322184295,8337159718]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar153,lp7469ffa97ar196,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar193,lp7469ffa97ar170,lp7469ffa97ar166,lp7469ffa97ar169],[1,4648632291,5073058675,87205222482,43087776530,18529360738,100,838006664,16322184295,22086021803,8749848658,1126850430,171719119,263027325,8749848658,1428356525,17351847717,31031393676]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar72,lp7469ffa97ar154,lp7469ffa97ar160,lp7469ffa97ar198,lp7469ffa97ar199,lp7469ffa97ar200,lp7469ffa97ar201,lp7469ffa97ar202,lp7469ffa97ar193,lp7469ffa97ar203],[2,7266111950,32255494262,4803227214,200,1676013328,2856713050,8306245409,18624697081,8478579731,-2448201172,8368074027,2253700860,343438238,4380168316,526054650,5227412348,-9297264582]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar160,lp7469ffa97ar199,lp7469ffa97ar200,lp7469ffa97ar202,lp7469ffa97ar193,lp7469ffa97ar204,lp7469ffa97ar205,lp7469ffa97ar206],[1,5073058675,12056382854,16127747131,2401613607,100,838006664,5128311527,1428356525,8337159718,-1224100586,1126850430,171719119,263027325,9361898951,-640540061,1549544097,6748192777]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar52,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar130,lp7469ffa97ar99,lp7469ffa97ar172,lp7469ffa97ar154,lp7469ffa97ar200,lp7469ffa97ar202,lp7469ffa97ar204,lp7469ffa97ar205,lp7469ffa97ar207,lp7469ffa97ar208,lp7469ffa97ar87],[2,10440141132,34703695434,2355026042,200,1676013328,2856713050,11909370963,7344603516,12649882537,1763253613,343438238,526054650,-1281080122,3099088194,2253700860,2973711488,48816636219]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar81,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar160,lp7469ffa97ar200,lp7469ffa97ar202,lp7469ffa97ar204,lp7469ffa97ar205,lp7469ffa97ar207,lp7469ffa97ar208,lp7469ffa97ar105,lp7469ffa97ar97,lp7469ffa97ar176],[1,5073058675,6667415048,16127747131,2401613607,100,838006664,1428356525,-1224100586,171719119,263027325,-640540061,1549544097,1126850430,1486855744,20393542572,16322184295,18723797902]⟩]
private theorem lp7469ffa97ak13:FQ.allOk 17 lp7469ffa97ac13=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac14:List FQ.C:=[⟨[lp7469ffa97ar148,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar72,lp7469ffa97ar152,lp7469ffa97ar154,lp7469ffa97ar160,lp7469ffa97ar198,lp7469ffa97ar199,lp7469ffa97ar200,lp7469ffa97ar202,lp7469ffa97ar193,lp7469ffa97ar209],[2,7266111950,32255494262,4803227214,200,1676013328,2856713050,8306245409,18624697081,4917096266,8478579731,-2448201172,8368074027,2253700860,343438238,526054650,5227412348,4380168316]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar154,lp7469ffa97ar210,lp7469ffa97ar211,lp7469ffa97ar212,lp7469ffa97ar213,lp7469ffa97ar77,lp7469ffa97ar214],[6,27891793746,1030314714,134669323050,28719442116,7677907616,600,5028039984,8570139150,26930942490,79879904818,21310776356,51749128406,56371992244,-78680070896,20672526311,6761102580,1578163950]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar153,lp7469ffa97ar154,lp7469ffa97ar210,lp7469ffa97ar212,lp7469ffa97ar215,lp7469ffa97ar216,lp7469ffa97ar217,lp7469ffa97ar97],[1,4648632291,1126850430,171719119,14117442952,2867096782,3528751963,100,838006664,1428356525,12673491835,4191621694,9264680369,-12793432332,1176566246,263027325,7795767954,16322184295]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar71,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar210,lp7469ffa97ar212,lp7469ffa97ar215,lp7469ffa97ar216,lp7469ffa97ar218,lp7469ffa97ar219],[4,18594529164,4507401720,686876476,11473197328,28234873904,400,3352026656,5713426100,19415812532,28234849904,50698777540,22941284524,-51176134428,8236225497,1052109300,14122247152,11171644140]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar83,lp7469ffa97ar151,lp7469ffa97ar184,lp7469ffa97ar154,lp7469ffa97ar212,lp7469ffa97ar161,lp7469ffa97ar215,lp7469ffa97ar216,lp7469ffa97ar220],[14,65080852074,15775906020,2404067666,190336809250,212343124034,47067926298,1400,11732093296,19996991350,67508575230,40336007400,123883670178,-40336007400,100115204806,2438315849,3682382550,194906491628]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar154,lp7469ffa97ar210,lp7469ffa97ar212,lp7469ffa97ar221,lp7469ffa97ar77,lp7469ffa97ar190,lp7469ffa97ar195],[10,46486322910,7467158158,64878247628,2512103996,1000,8380066640,12759383076,1524182174,53391159534,95551846534,8221041128,58951627878,-112342787412,15663546437,11268504300,1717191190,2630273250]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar153,lp7469ffa97ar212,lp7469ffa97ar177,lp7469ffa97ar78,lp7469ffa97ar178,lp7469ffa97ar87,lp7469ffa97ar168,lp7469ffa97ar222],[10,46486322910,11268504300,50730586750,8221041128,123829875506,61463731874,1000,8380066640,163221842950,95551846534,-112342787412,15663546437,1717191190,2630273250,45924001376,14283565250,112342787412]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar21,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar70,lp7469ffa97ar223,lp7469ffa97ar154,lp7469ffa97ar212,lp7469ffa97ar161,lp7469ffa97ar177,lp7469ffa97ar78,lp7469ffa97ar178,lp7469ffa97ar105,lp7469ffa97ar224,lp7469ffa97ar97,lp7469ffa97ar225],[1,4648632291,1126850430,28749382884,18529360738,100,1428356525,838006664,43256947206,17260920789,47435214407,-3182845278,171719119,263027325,-13256950206,16422914125,16322184295,47491999217]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar223,lp7469ffa97ar151,lp7469ffa97ar184,lp7469ffa97ar154,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar161,lp7469ffa97ar228,lp7469ffa97ar77,lp7469ffa97ar229,lp7469ffa97ar186],[3960,18408583872360,680007711240,73376268522480,396000,1561384261251,343049168439,4380046319928,15371691296924,22785693383252,35461591769063,98426497977454,19065639279974,106143585281496,-20793882456378,4462327702800,1041588207000,1414072959750]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar83,lp7469ffa97ar212,lp7469ffa97ar161,lp7469ffa97ar228,lp7469ffa97ar77,lp7469ffa97ar229,lp7469ffa97ar88,lp7469ffa97ar230,lp7469ffa97ar231,lp7469ffa97ar232],[10,46486322910,1717191190,684492932020,1258960402642,1558960372642,185293607380,1000,81610921475,1032254439380,2193642607050,-413560413610,11268504300,2630273250,67327356225,633762345270,39849209411,71318352182]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar83,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar161,lp7469ffa97ar228,lp7469ffa97ar77,lp7469ffa97ar229,lp7469ffa97ar88,lp7469ffa97ar233],[42,195242556222,7212202998,154573640552,6973971912,186137632434,778233150996,4200,342765870195,58494823798,-10653161040,313256475522,287076041546,-63286941900,47327718060,11047147650,282774896145,35196279888]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar83,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar234,lp7469ffa97ar161,lp7469ffa97ar228,lp7469ffa97ar77,lp7469ffa97ar229,lp7469ffa97ar88,lp7469ffa97ar235,lp7469ffa97ar236,lp7469ffa97ar87],[6,27891793746,1030314714,290175051805,111176164428,600,48966552885,68690658272,180931774896,2627693910,175091929318,-34181191620,6761102580,1578163950,40396413735,77707315389,2514019992,307987697229]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar83,lp7469ffa97ar154,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar161,lp7469ffa97ar228,lp7469ffa97ar77,lp7469ffa97ar229,lp7469ffa97ar88,lp7469ffa97ar237,lp7469ffa97ar238],[2,9297264582,343438238,90613886666,31715601152,37058721476,200,16322184295,118898279514,46119628434,130854716632,103057665186,-19773797180,2253700860,526054650,13465471245,15884235310,1676013328]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar83,lp7469ffa97ar154,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar161,lp7469ffa97ar228,lp7469ffa97ar77,lp7469ffa97ar229,lp7469ffa97ar88,lp7469ffa97ar237,lp7469ffa97ar238],[2,9297264582,343438238,31715601152,90613886666,37058721476,200,16322184295,150613880666,46119628434,130854716632,103057665186,-19773797180,2253700860,526054650,13465471245,15884235310,1676013328]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar223,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar154,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar161,lp7469ffa97ar239,lp7469ffa97ar240],[3,13945896873,3380551290,515157357,97752668475,103719848216,55588082214,300,2514019992,4285069575,13465471245,2537058370,15242214403,34775191956,17007570411,47321644787,9548535834,789081975]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar223,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar154,lp7469ffa97ar226,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar161,lp7469ffa97ar158,lp7469ffa97ar241],[3,13945896873,3380551290,515157357,97752668475,103719848216,55588082214,300,2514019992,4285069575,13465471245,2537058370,15242214403,34775191956,17007570411,47321644787,789081975,9548535834]⟩]
private theorem lp7469ffa97ak14:FQ.allOk 17 lp7469ffa97ac14=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac15:List FQ.C:=[⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar226,lp7469ffa97ar210,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar242,lp7469ffa97ar203,lp7469ffa97ar243],[12,13522205160,2060629428,11190889318,10856260186,150024395256,1200,10056079968,12275988747,4864289553,62045877478,13521847982,36163966800,-57644300332,35610489784,-70199106136,-55783587492,3156327900]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar226,lp7469ffa97ar210,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar204,lp7469ffa97ar205,lp7469ffa97ar243],[12,13522205160,2060629428,11190889318,10856260186,150024395256,1200,10056079968,12275988747,4864289553,62045877478,13521847982,36163966800,-57644300332,35610489784,-51604576972,18594529164,3156327900]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar149,lp7469ffa97ar150,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar83,lp7469ffa97ar184,lp7469ffa97ar226,lp7469ffa97ar210,lp7469ffa97ar212,lp7469ffa97ar227,lp7469ffa97ar244,lp7469ffa97ar209,lp7469ffa97ar243],[12,13522205160,2060629428,11190889318,10856260186,150024395256,1200,10056079968,12275988747,4864289553,62045877478,13521847982,36163966800,-57644300332,35610489784,14415518644,55783587492,3156327900]⟩]
private theorem lp7469ffa97ak15:FQ.allOk 17 lp7469ffa97ac15=true:=by decide +kernel
@[reducible] private noncomputable def lp7469ffa97ac16:List FQ.C:=[⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar77,lp7469ffa97ar190,lp7469ffa97ar245,lp7469ffa97ar192,lp7469ffa97ar246],[30,139458968730,152191760250,25449838822,24663123384,173806519286,371489626518,184391195622,3000,25140199920,42850695750,163221842950,286655539602,187962557244,33805512900,5151573570,84257090559,7890819750,84257090559]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar247,lp7469ffa97ar162,lp7469ffa97ar78,lp7469ffa97ar195,lp7469ffa97ar246],[30,139458968730,152191760250,25449838822,24663123384,173806519286,371489626518,184391195622,3000,25140199920,42850695750,163221842950,286655539602,187962557244,84257090559,33805512900,5151573570,7890819750,84257090559]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar38,lp7469ffa97ar124,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar248,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar246],[30,139458968730,152191760250,25449838822,24663123384,173806519286,371489626518,184391195622,3000,25140199920,42850695750,163221842950,286655539602,187962557244,84257090559,33805512900,5151573570,7890819750,84257090559]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar151,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar196,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar193,lp7469ffa97ar249,lp7469ffa97ar250,lp7469ffa97ar100,lp7469ffa97ar251,lp7469ffa97ar197],[1,4648632291,883025355,5352329542,18529360738,100,24647667458,101181210523,-39547594360,28523645838,1126850430,171719119,263027325,28523645838,838006664,1923670131,16705549803,4190033320,57485240661]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar65,lp7469ffa97ar81,lp7469ffa97ar124,lp7469ffa97ar67,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar103,lp7469ffa97ar184,lp7469ffa97ar153,lp7469ffa97ar160,lp7469ffa97ar248,lp7469ffa97ar162,lp7469ffa97ar163,lp7469ffa97ar164,lp7469ffa97ar252,lp7469ffa97ar186,lp7469ffa97ar197,lp7469ffa97ar87],[4,18594529164,13150452075,36798679216,74117442952,400,1923670131,29579824055,7141782625,250831231612,-81243572200,75621180732,4507401720,686876476,1052109300,75621180732,1428356525,114520754784,76059526159]⟩,⟨[lp7469ffa97ar148,lp7469ffa97ar81,lp7469ffa97ar183,lp7469ffa97ar67,lp7469ffa97ar82,lp7469ffa97ar76,lp7469ffa97ar69,lp7469ffa97ar70,lp7469ffa97ar130,lp7469ffa97ar71,lp7469ffa97ar184,lp7469ffa97ar152,lp7469ffa97ar154,lp7469ffa97ar160,lp7469ffa97ar253,lp7469ffa97ar254,lp7469ffa97ar201,lp7469ffa97ar255,lp7469ffa97ar246],[3,12229310047,12910549404,37928416697,17659665517,300,2514019992,4285069575,3897270226,6395221167,18453924684,13945896873,907404248,17237347634,3380551290,515157357,37934726562,789081975,7841118522]⟩]
private theorem lp7469ffa97ak16:FQ.allOk 18 lp7469ffa97ac16=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF3263x65:Rules53 .f 32 ⟨30000003000,11470642262,-29999997000,6027327800,17499697316,-23527009116,-1177513021,0,4648632291,18453950441,838006664,1428356525,-12913372829,100,1126850430,171719119,263027325⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 0 ζ h.q.hc h.q.hv.1 h.q.hs h.bi h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pos un ez ezr erz az hz.hw t0 y0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.so h.cz h.limit h.pay.pos ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x2 d1x3 d2x0
     ·rcases step53 a (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut ez erz y0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit ut ez erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp7469ffa97ak0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.bi h.cz h.pay.pos un ez ezr erz az hz.hw t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 13 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz un ez ezr az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ez t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x2 d1x3 d2x0
     ·rcases step53 a (10) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.cz h.limit h.pay.pos ut ez erz hz.hw y0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·rcases h.zero67 with d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr t0 y0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d4x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.limit ut ez ezr hz.hw t0 y0 d1x0 d4x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d3x0 d3x1 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·rcases h.zero67plus with d4x0|d4x0|d4x0|d4x0|⟨d4x0,d4x1⟩|d4x0|d4x0|d4x0
       ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d4x0)
       ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 2 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr t0 y0 d1x3 d3x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x1
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d4x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d0x0 d1x3 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 4 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d2x0 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 0 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 1 ζ h.q.hc h.q.hL h.q.hX h.q.hr h.bi h.cz h.pay.pole.1 re un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 3 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 un ezr t0 y0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz ut ez erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hr h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 6 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pole.1 ut ezr erz hz.hw t0 y0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp7469ffa97ak2 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 11 ζ h.q.hc h.q.hL h.q.hX h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ez ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz h.limit ut ez erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak10 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak9 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp7469ffa97ak4 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos ut ez kwz y0 d0x0 d1x0 d3x0
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact False.elim (FQ.f1 lp7469ffa97ak0 1 d1x0 d4x0)
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos ut ay y0 d0x0 d1x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 3 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.q.hK h.bi h.cz h.pay.pos ut y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz h.pay.pos ut ez tf y0 d1x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos ut tf y0 d0x0 d1x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez tf y0 d1x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.so h.cz ut ez tf y0 d1x0 d4x1 d4x2 d4x3
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 0 d1x0 d2x0)
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp7469ffa97ak4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases splitGap53 h.modT (by decide) (0) with d5x0|d5x0
        ·exact False.elim (FQ.f2 lp7469ffa97ak1 0 d1x0 d3x0 d5x0)
        ·rcases splitMultiple53 hb0 (by decide) (-2) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos ez kwz y0 d0x0 d3x0 d5x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos y0 d0x0 d3x0 d4x0 d5x0 d6x0
      ·rcases splitGap53 h.q.hp (by decide) (3) with d4x0|d4x0
       ·exact False.elim (FQ.f6 lp7469ffa97ak4 0 h.q.hv.1 ez kwz tf d4x0)
       ·rcases step53 T (15) with d5x0|d5x0
        ·rcases h.neg hz with d6x0|⟨d6x0,d6x1⟩
         ·rcases step53 T (10) with d7x0|d7x0
          ·rcases step53 w (0) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz uk ez tf y0 d0x0 d2x1 d3x0 d3x2 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos uk ez tf y0 d0x0 d2x1 d3x0 d3x2 d8x0
          ·rcases splitGap53 h.modT (by decide) (2) with d8x0|d8x0
           ·exact False.elim (FQ.f2 lp7469ffa97ak1 1 um d7x0 d8x0)
           ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos uk ez tf y0 d0x0 d3x0 d6x0 d8x0
         ·rcases splitGap53 h.modT (by decide) (3) with d7x0|d7x0
          ·rcases splitMultiple53 hb0 (by decide) (-2) with d8x0|d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz um ez kwz y0 d0x0 d2x1 d3x2 d6x0 d7x0 d8x0
           ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 9 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz um kwz y0 d0x0 d2x1 d3x2 d4x0 d6x0 d7x0 d8x0
          ·exact False.elim (FQ.f2 lp7469ffa97ak1 2 d3x0 d5x0 d7x0)
        ·rcases splitGap53 h.modT (by decide) (3) with d6x0|d6x0
         ·exact False.elim (FQ.f2 lp7469ffa97ak1 3 um d5x0 d6x0)
         ·rcases splitMultiple53 hb0 (by decide) (-2) with d7x0|d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos um uk ez kwz y0 d0x0 d6x0 d7x0
          ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hi h.bi h.cz h.pay.pos um uk y0 d0x0 d4x0 d6x0 d7x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 ve d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp7469ffa97ak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 ve d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 un av cm hg ie z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 10 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg ie z0x0 z0x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 10 ζ h.q.hL h.q.hX h.q.he.2 h.bi h.so h.cz h.pay.pos ut uv cm hg ie z0x0 z0x1 d0x0 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp7469ffa97ak0 0 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 3 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d0x1 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um av cm hg z0x0 z0x1 d1x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 5 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 4 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos um av cm hg z0x0 z0x1 d1x1 d3x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 11 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv cm hg z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 6 ζ h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un uv av cm ie ef her z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7469ffa97ak16 0 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 7 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7469ffa97ak16 1 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hg hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7469ffa97ak16 2 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·rcases splitGap53 h.q.hp (by decide) (7) with d2x0|d2x0
      ·rcases step53 w (10) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 9 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos ut hg hk wax0 wax1 wax2 wax3 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 12 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut hk g0x0 wax1 wax2 wax3 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 13 ζ h.q.hc h.q.hi h.bi h.so h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax2 wax3 d1x0 d2x0
     ·rcases step53 T (2) with d2x0|d2x0
      ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 10 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos hg hk wax0 wax1 wax2 wax3 d0x0 d1x0 d3x0 d4x0
        ·have vr:=hv d4x0
         exact False.elim (FQ.f1 lp7469ffa97ak0 0 d1x0 d4x4)
       ·rcases step53 w (10) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7469ffa97ak16 3 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz uv hg hk wax0 wax1 wax2 wax3 d0x0 d1x1 d2x0 d3x0 d3x2 d4x0
        ·rcases step53 k (4) with d5x0|d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 14 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos um hk g0x0 wax1 wax2 wax3 d1x0 d4x0 d5x0
         ·rcases splitGap53 h.q.hp (by decide) (7) with d6x0|d6x0
          ·exact False.elim (FQ.f4 lp7469ffa97ak3 0 h.q.he.2 hk d4x0 d5x0 d6x0)
          ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak11 15 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos um ie hk g0x0 wax1 wax2 wax3 d1x0 d4x0 d6x0
      ·rcases step53 w (10) with d3x0|d3x0
       ·rcases h.vCases with d4x0|⟨d4x0,d4x1,d4x2,d4x3,d4x4,d4x5⟩
        ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7469ffa97ak16 4 ζ h.q.hc h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos um av hg hk wax0 wax1 wax2 wax3 d0x0 d1x1 d3x0 d4x0
        ·have vr:=hv d4x0
         exact False.elim (FQ.f1 lp7469ffa97ak0 2 d2x0 d4x4)
       ·rcases step53 k (4) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 11 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos um hg wax0 wax1 wax2 wax3 d0x0 d2x0 d3x0 d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak12 0 ζ h.q.hc h.q.he.2 h.bi h.so h.cz h.pay.pos um uv hk g0x0 wax1 wax2 wax3 d2x0 d3x0 d4x0
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak12 1 ζ h.q.hc h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 re uk ur ie g0x0 wax0 wax1 wax2 d0x0
    ·have vr:=hv d0x0
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak12 2 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk g0x0 wax0 wax1 wax2 d0x0 d0x5 vr
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp7469ffa97ak16 5 ζ h.q.he.2 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 re un av cm ie hk lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp7469ffa97ak0 3 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 12 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv ue ie hk rv lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 13 ζ h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um ut uv hk lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 14 ζ h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 re uk ur ie xmu y d1x0 d1x1 d2x0 d2x1 d3x0
      ·have vr:=hv d3x0
       exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak13 15 ζ h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 hk xmu y d1x0 d1x1 d2x0 d2x1 d3x0 d3x5 vr
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 0 ζ h.q.hv.2 h.bi h.so h.cz h.pay.pos ut uv ue cm ie hk rv lmu xmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lp7469ffa97ak5 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp7469ffa97ak5 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 1 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.so h.cz h.pay.pos ut av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 k (17) with d1x0|d1x0
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 2 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.q.ha h.cz h.pay.pos h.pay.pole.1 hg ie la high.eq wax0 wax1 d1x0 d2x0
      ·exact False.elim (FQ.f9 lp7469ffa97ak6 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.b0 h.so hg high.eq wax0 d0x0 d2x2)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.bi h.cz h.pay.pos h.pay.pole.1 un av hg la high.eq wax0 wax1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 4 ζ h.q.hc h.q.hL h.q.hX h.q.hi h.bi h.so h.cz h.pay.pos ut uv av ie high.eq g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 5 ζ h.q.hc h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ut av hg ie la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp7469ffa97ak6 1 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp7469ffa97ak6 2 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp7469ffa97ak12 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.2 h.bi h.so h.cz h.pay.pos um hg high.eq wax0 wax1 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp7469ffa97ak4 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 7 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax1 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp7469ffa97ak0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 8 ζ h.q.hc h.q.hX h.bi h.cz h.pay.pos h.pay.floor uv av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases step53 p (53) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 9 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.q.hv.2 h.bi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 10 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.2 h.q.ha h.bi h.cz ut lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 11 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp7469ffa97ak4 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 12 ζ h.q.hc h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 13 ζ h.q.hc h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 14 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak14 15 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.hv.2 h.bi h.cz h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak15 0 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak15 1 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp7469ffa97ak15 2 ζ h.q.hL h.q.hX h.q.he.2 h.q.hv.2 h.bi h.cz h.pay.pos h.pay.pole.1 ut av lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF3263x65

section ProofsLocalPay71PriceProofF3263x59
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp1564cf3ccar0:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp1564cf3ccar1:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp1564cf3ccar2:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lp1564cf3ccar3:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lp1564cf3ccar4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp1564cf3ccar5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp1564cf3ccar6:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp1564cf3ccar7:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp1564cf3ccar8:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp1564cf3ccar9:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lp1564cf3ccar10:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp1564cf3ccar11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp1564cf3ccar12:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lp1564cf3ccar13:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp1564cf3ccar14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lp1564cf3ccar15:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lp1564cf3ccar16:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp1564cf3ccar17:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp1564cf3ccar18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp1564cf3ccar19:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp1564cf3ccar20:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp1564cf3ccar21:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp1564cf3ccar22:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp1564cf3ccar23:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp1564cf3ccar24:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp1564cf3ccar25:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp1564cf3ccar26:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1564cf3ccar27:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lp1564cf3ccar28:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp1564cf3ccar29:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp1564cf3ccar30:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lp1564cf3ccar31:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lp1564cf3ccar32:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 32))
private noncomputable def lp1564cf3ccar33:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def lp1564cf3ccar34:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp1564cf3ccar35:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp1564cf3ccar36:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp1564cf3ccar37:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lp1564cf3ccar38:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp1564cf3ccar39:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def lp1564cf3ccar40:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp1564cf3ccar41:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp1564cf3ccar42:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp1564cf3ccar43:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp1564cf3ccar44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lp1564cf3ccar45:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def lp1564cf3ccar46:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp1564cf3ccar47:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 2))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 4))
private noncomputable def lp1564cf3ccar48:FQ.R:=.le (.k 32) (.v 5)
private noncomputable def lp1564cf3ccar49:FQ.R:=.le (.add (.v 2) (.v 0)) (.v 6)
private noncomputable def lp1564cf3ccar50:FQ.R:=.eq (.v 4) (.sub (.add (.mul (2) (.v 5)) (.v 7)) (.v 8))
private noncomputable def lp1564cf3ccar51:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 8)) (.v 4))) (.mul (5) (.k 32))
private noncomputable def lp1564cf3ccar52:FQ.R:=.le (.k 3) (.v 7)
private noncomputable def lp1564cf3ccar53:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def lp1564cf3ccar54:FQ.R:=.le (.v 6) (.k 0)
private noncomputable def lp1564cf3ccar55:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp1564cf3ccar56:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def lp1564cf3ccar57:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 32))
private noncomputable def lp1564cf3ccar58:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp1564cf3ccar59:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp1564cf3ccar60:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp1564cf3ccar61:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def lp1564cf3ccar62:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (14620881994) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (6074210032) (.v 3))) (.mul (17647859602) (.sub (.v 4) (.v 5)))) (.mul (23722053634) (.v 6))) (.mul (-2077590225) (.sub (.v 7) (.v 5)))) (.mul (4530664116) (.v 8))) (.mul (778513569) (.v 9))) (.mul (2673062229) (.v 10))) (.mul (100) (.v 11))) (.mul (1130570711) (.v 12))) (.mul (185360254) (.v 13))) (.mul (256852458) (.v 14))) (.k 0)
private noncomputable def lp1564cf3ccar63:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp1564cf3ccar64:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp1564cf3ccar65:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp1564cf3ccar66:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp1564cf3ccar67:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp1564cf3ccar68:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp1564cf3ccar69:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp1564cf3ccar70:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp1564cf3ccar71:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp1564cf3ccar72:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp1564cf3ccar73:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp1564cf3ccar74:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp1564cf3ccar75:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp1564cf3ccar76:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp1564cf3ccar77:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lp1564cf3ccar78:FQ.R:=.le (.mul (-2) (.k 32)) (.v 13)
private noncomputable def lp1564cf3ccar79:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp1564cf3ccar80:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1564cf3ccar81:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp1564cf3ccar82:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp1564cf3ccar83:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1564cf3ccar84:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp1564cf3ccar85:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp1564cf3ccar86:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 2)))
private noncomputable def lp1564cf3ccar87:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1564cf3ccar88:FQ.R:=.le (.mul (32) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1564cf3ccar89:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp1564cf3ccar90:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp1564cf3ccar91:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp1564cf3ccar92:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp1564cf3ccar93:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp1564cf3ccar94:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp1564cf3ccar95:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp1564cf3ccar96:FQ.R:=.le (.sub (.mul (2) (.v 7)) (.mul (2) (.v 0))) (.v 15)
private noncomputable def lp1564cf3ccar97:FQ.R:=.le (.v 7) (.add (.v 4) (.v 0))
private noncomputable def lp1564cf3ccar98:FQ.R:=.le (.k 32) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1564cf3ccar99:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp1564cf3ccar100:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1564cf3ccar101:FQ.R:=.le (.v 15) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp1564cf3ccar102:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp1564cf3ccar103:FQ.R:=.le (.v 3) (.sub (.v 15) (.mul (2) (.v 7)))
private noncomputable def lp1564cf3ccar104:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 15))
private noncomputable def lp1564cf3ccar105:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar106:FQ.R:=.le (.v 15) (.k 1)
private noncomputable def lp1564cf3ccar107:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp1564cf3ccar108:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp1564cf3ccar109:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp1564cf3ccar110:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp1564cf3ccar111:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp1564cf3ccar112:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 21)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp1564cf3ccar113:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.v 15) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar114:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar115:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 15)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp1564cf3ccar117:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.v 15) (.mul (3) (.sub (.k 1) (.v 6)))) (.v 6)) (.mul (4) (.v 7)))))
private noncomputable def lp1564cf3ccar118:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 15))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp1564cf3ccar119:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 15)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp1564cf3ccar120:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 15)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp1564cf3ccar121:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 15))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 15)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar122:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp1564cf3ccar123:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 15))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp1564cf3ccar124:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp1564cf3ccar125:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp1564cf3ccar126:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp1564cf3ccar127:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (14620881994) (.v 1))) (.mul (-29999997000) (.v 2))) (.mul (6074210032) (.v 3))) (.mul (17647859602) (.sub (.v 4) (.v 5)))) (.mul (23722053634) (.v 6))) (.mul (-2077590225) (.sub (.v 7) (.v 5)))) (.mul (4530664116) (.v 8))) (.mul (5000) (.v 6))) (.mul (778513569) (.v 9))) (.mul (2673062229) (.v 10))) (.mul (-12783931344) (.v 11))) (.mul (100) (.v 12))) (.mul (1130570711) (.v 13))) (.mul (185360254) (.v 14))) (.mul (256852458) (.v 15))) (.k 0)
private noncomputable def lp1564cf3ccar128:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lp1564cf3ccar129:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lp1564cf3ccar130:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def lp1564cf3ccar131:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def lp1564cf3ccar132:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp1564cf3ccar133:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 15)
private noncomputable def lp1564cf3ccar134:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp1564cf3ccar135:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp1564cf3ccar136:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp1564cf3ccar137:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1564cf3ccar138:FQ.R:=.le (.mul (-15) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar139:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp1564cf3ccar140:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp1564cf3ccar141:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def lp1564cf3ccar142:FQ.R:=.le (.mul (4) (.k 32)) (.v 13)
private noncomputable def lp1564cf3ccar143:FQ.R:=.le (.mul (3) (.k 32)) (.v 14)
private noncomputable def lp1564cf3ccar144:FQ.R:=.le (.mul (30) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar145:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lp1564cf3ccar146:FQ.R:=.le (.mul (-13) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar147:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1564cf3ccar148:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lp1564cf3ccar149:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar150:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1564cf3ccar151:FQ.R:=.le (.v 7) (.k 42)
private noncomputable def lp1564cf3ccar152:FQ.R:=.le (.add (.k 42) (.k 1)) (.v 7)
private noncomputable def lp1564cf3ccar153:FQ.R:=.le (.k 0) (.v 16)
private noncomputable def lp1564cf3ccar154:FQ.R:=.le (.add (.v 16) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp1564cf3ccar155:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 16)
private noncomputable def lp1564cf3ccar156:FQ.R:=.le (.v 11) (.v 4)
private noncomputable def lp1564cf3ccar157:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp1564cf3ccar158:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 16)) (.add (.v 7) (.v 4))
private noncomputable def lp1564cf3ccar159:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def lp1564cf3ccar160:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lp1564cf3ccar161:FQ.R:=.le (.mul (-10) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar162:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp1564cf3ccar163:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lp1564cf3ccar164:FQ.R:=.le (.mul (2) (.k 32)) (.v 13)
private noncomputable def lp1564cf3ccar165:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar166:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lp1564cf3ccar167:FQ.R:=.le (.k 32) (.v 14)
private noncomputable def lp1564cf3ccar168:FQ.R:=.le (.mul (6) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar169:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def lp1564cf3ccar170:FQ.R:=.le (.sub (.v 16) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lp1564cf3ccar171:FQ.R:=.le (.mul (2) (.k 32)) (.v 11)
private noncomputable def lp1564cf3ccar172:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp1564cf3ccar173:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp1564cf3ccar174:FQ.R:=.eq (.v 11) (.mul (3) (.k 32))
private noncomputable def lp1564cf3ccar175:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp1564cf3ccar176:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 11)) (.k 32))
private noncomputable def lp1564cf3ccar177:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp1564cf3ccar178:FQ.R:=.le (.mul (4) (.v 11)) (.v 16)
private noncomputable def lp1564cf3ccar179:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lp1564cf3ccar180:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 16)) (.v 0))
private noncomputable def lp1564cf3ccar181:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp1564cf3ccar182:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 16)) (.v 4))
private noncomputable def lp1564cf3ccar183:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lp1564cf3ccar184:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar185:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 14))
private noncomputable def lp1564cf3ccar186:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def lp1564cf3ccar187:FQ.R:=.le (.k 3) (.v 16)
private noncomputable def lp1564cf3ccar188:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lp1564cf3ccar189:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lp1564cf3ccar190:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lp1564cf3ccar191:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 6)
private noncomputable def lp1564cf3ccar192:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 3)
private noncomputable def lp1564cf3ccar193:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp1564cf3ccar194:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 16)) (.v 6)) (.v 9)
private noncomputable def lp1564cf3ccar195:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 16) (.v 0))) (.v 6))
private noncomputable def lp1564cf3ccar196:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp1564cf3ccar197:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lp1564cf3ccar198:FQ.R:=.le (.mul (-12) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar199:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp1564cf3ccar200:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lp1564cf3ccar201:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def lp1564cf3ccar202:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 16))
private noncomputable def lp1564cf3ccar203:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar204:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp1564cf3ccar205:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp1564cf3ccar206:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 11)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp1564cf3ccar207:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp1564cf3ccar208:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 16))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp1564cf3ccar209:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 16)) (.k 0)
private noncomputable def lp1564cf3ccar210:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 16)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp1564cf3ccar211:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1564cf3ccar212:FQ.R:=.le (.mul (-9) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar213:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp1564cf3ccar214:FQ.R:=.eq (.v 11) (.mul (2) (.k 32))
private noncomputable def lp1564cf3ccar215:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def lp1564cf3ccar216:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lp1564cf3ccar217:FQ.R:=.le (.v 17) (.k 32)
private noncomputable def lp1564cf3ccar218:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 16) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 17)
private noncomputable def lp1564cf3ccar219:FQ.R:=.le (.v 17) (.mul (2) (.k 32))
private noncomputable def lp1564cf3ccar220:FQ.R:=.le (.v 17) (.mul (3) (.k 32))
private noncomputable def lp1564cf3ccar221:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp1564cf3ccar222:FQ.R:=.le (.sub (.v 17) (.k 32)) (.v 13)
private noncomputable def lp1564cf3ccar223:FQ.R:=.le (.sub (.v 17) (.mul (2) (.k 32))) (.v 14)
private noncomputable def lp1564cf3ccar224:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 17))) (.v 15)
@[reducible] private noncomputable def lp1564cf3ccac0:List FQ.C:=[⟨[lp1564cf3ccar0,lp1564cf3ccar1],[1,1]⟩,⟨[lp1564cf3ccar1,lp1564cf3ccar0],[1,1]⟩,⟨[lp1564cf3ccar2,lp1564cf3ccar3],[1,1]⟩]
private theorem lp1564cf3ccak0:FQ.allOk 1 lp1564cf3ccac0=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac1:List FQ.C:=[⟨[lp1564cf3ccar4,lp1564cf3ccar5],[1,1]⟩]
private theorem lp1564cf3ccak1:FQ.allOk 3 lp1564cf3ccac1=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac2:List FQ.C:=[⟨[lp1564cf3ccar6,lp1564cf3ccar7,lp1564cf3ccar8,lp1564cf3ccar9,lp1564cf3ccar10],[4,4,4,1,4]⟩,⟨[lp1564cf3ccar11,lp1564cf3ccar12,lp1564cf3ccar13,lp1564cf3ccar14,lp1564cf3ccar15,lp1564cf3ccar16,lp1564cf3ccar17],[10,12,-6,1,10,-6,2]⟩,⟨[lp1564cf3ccar11,lp1564cf3ccar18,lp1564cf3ccar19,lp1564cf3ccar20,lp1564cf3ccar21,lp1564cf3ccar22],[2,1,1,1,-3,1]⟩]
private theorem lp1564cf3ccak2:FQ.allOk 6 lp1564cf3ccac2=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac3:List FQ.C:=[⟨[lp1564cf3ccar6,lp1564cf3ccar23,lp1564cf3ccar24,lp1564cf3ccar25,lp1564cf3ccar26,lp1564cf3ccar27,lp1564cf3ccar28,lp1564cf3ccar29,lp1564cf3ccar30],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1564cf3ccar6,lp1564cf3ccar23,lp1564cf3ccar24,lp1564cf3ccar25,lp1564cf3ccar26,lp1564cf3ccar27,lp1564cf3ccar28,lp1564cf3ccar29,lp1564cf3ccar31],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp1564cf3ccar6,lp1564cf3ccar23,lp1564cf3ccar24,lp1564cf3ccar25,lp1564cf3ccar26,lp1564cf3ccar27,lp1564cf3ccar29,lp1564cf3ccar32,lp1564cf3ccar33],[14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp1564cf3ccak3:FQ.allOk 8 lp1564cf3ccac3=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac4:List FQ.C:=[⟨[lp1564cf3ccar11,lp1564cf3ccar18,lp1564cf3ccar34,lp1564cf3ccar25,lp1564cf3ccar35,lp1564cf3ccar36,lp1564cf3ccar37,lp1564cf3ccar38,lp1564cf3ccar39,lp1564cf3ccar40],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp1564cf3ccar6,lp1564cf3ccar18,lp1564cf3ccar24,lp1564cf3ccar41,lp1564cf3ccar27,lp1564cf3ccar42,lp1564cf3ccar43,lp1564cf3ccar44,lp1564cf3ccar45,lp1564cf3ccar46],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp1564cf3ccar6,lp1564cf3ccar18,lp1564cf3ccar47,lp1564cf3ccar48,lp1564cf3ccar49,lp1564cf3ccar50,lp1564cf3ccar51,lp1564cf3ccar52,lp1564cf3ccar53,lp1564cf3ccar54],[56,8,8,8,24,-4,-1,4,20,24]⟩,⟨[lp1564cf3ccar11,lp1564cf3ccar18,lp1564cf3ccar34,lp1564cf3ccar55,lp1564cf3ccar56,lp1564cf3ccar57,lp1564cf3ccar58,lp1564cf3ccar59,lp1564cf3ccar60,lp1564cf3ccar61],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp1564cf3ccak4:FQ.allOk 9 lp1564cf3ccac4=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac5:List FQ.C:=[⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar70,lp1564cf3ccar71,lp1564cf3ccar72,lp1564cf3ccar73,lp1564cf3ccar74,lp1564cf3ccar75,lp1564cf3ccar76],[1,4530664116,32647842102,2252989397,15379121006,100,778513569,2673062229,11064290583,6469081737,6848198243,2077590225,6074210032,1130570711,185360254,256852458]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar82,lp1564cf3ccar83,lp1564cf3ccar84,lp1564cf3ccar85,lp1564cf3ccar86],[6,27183984696,6783424266,1112161524,142332321804,54607125840,75971125522,16303600514,600,4671081414,46710808131,109725216776,1541114748,60178454104,30672434757,9519527175]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar82,lp1564cf3ccar83,lp1564cf3ccar84,lp1564cf3ccar85,lp1564cf3ccar87,lp1564cf3ccar88],[6,27183984696,6783424266,1112161524,196939447644,75971125522,16303600514,600,4671081414,46710808131,55118090936,1541114748,114785579944,30672434757,54607125840,4132254285]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar82,lp1564cf3ccar83,lp1564cf3ccar84,lp1564cf3ccar89,lp1564cf3ccar90,lp1564cf3ccar87],[3,13591992348,3391712133,556080762,90205215252,8264508570,37985562761,8151800257,300,2335540707,35823554038,770557374,49128281402,8019186687,46710808131,19039054350]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar91,lp1564cf3ccar83,lp1564cf3ccar92,lp1564cf3ccar93,lp1564cf3ccar90,lp1564cf3ccar94],[2,9061328232,2261141422,370720508,47444107268,29241763988,30758242012,200,1557027138,5346124458,3173175725,513704916,59999994000,23722069634,31140538754,54862608388]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar73,lp1564cf3ccar91,lp1564cf3ccar83,lp1564cf3ccar92,lp1564cf3ccar90,lp1564cf3ccar95],[2,9061328232,2261141422,370720508,47444107268,12938163474,30758242012,200,1557027138,5346124458,16303600514,3173175725,513704916,-3747745782,31140538754,31140538754]⟩]
private theorem lp1564cf3ccak5:FQ.allOk 15 lp1564cf3ccac5=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac6:List FQ.C:=[⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar71,lp1564cf3ccar72,lp1564cf3ccar96,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar100],[4,18122656464,4522282844,741441016,165153309781,6200419800,17775227609,61516484024,400,440992047,17775227609,39124556491,13365311145,127135755987,23558143834,1027409832,2673062229]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar80,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar102,lp1564cf3ccar85,lp1564cf3ccar103],[4,18122656464,4522282844,741441016,156786995302,2638421929296,2512355981200,61516484024,400,528944337382,3114054276,31140538754,237577620601,1027409832,61898780766,20448289838,590843118148]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar104,lp1564cf3ccar105,lp1564cf3ccar106],[6,27183984696,6783424266,1112161524,257265027569,20200791680,175393164720,92274726036,600,46710808131,103255002230,18596689386,1541114748,30672434757,42894120866,2335540707,109143648802]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar107],[40,181226564640,45222828440,7414410160,2987683787110,1871467203924,862296125664,615164840240,4000,155702693770,4006,311405387540,1260288172900,123977909210,10274098320,204482898380,15570269377]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar108,lp1564cf3ccar109],[100,453066411600,113057071100,18536025400,4196418045960,1687115041880,1247139001520,1537912100600,10000,857882417320,778513468850,656442329060,309944823100,25685245800,511207245950,23431281641,15494396809]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar104,lp1564cf3ccar110],[2,9061328232,2261141422,370720508,126028793302,62432834662,43114813494,3892563839,30758242012,200,15570269377,39659007584,6198896462,513704916,10224144919,11677703535,778513569]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar111],[4,18122656464,4522282844,741441016,210536862924,93725126564,86229626988,31140534748,61516484024,400,10380180920,31140538754,63747743788,12397792924,1027409832,20448289838,259504523]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar112],[8,36245312928,9044565688,1482882032,441834087688,228970976808,172459253976,62281069496,123032968048,800,10380180920,62281077508,148255849416,24795585848,2054819664,40896579676,259504523]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar113,lp1564cf3ccar106],[2,9061328232,2261141422,370720508,79242104591,4189135044,50679252550,30758242012,200,5346124458,23203661934,27172100344,733329134,6198896462,513704916,778513569,23355407070]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar113,lp1564cf3ccar107],[40,181226564640,45222828440,7414410160,2051950143085,862296229820,615164840240,4000,155702753860,311405387540,324554518860,935733613980,123977929240,10274098320,204482898380,2003,15570269377]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar113,lp1564cf3ccar110],[4,18122656464,4522282844,741441016,201454204619,78154855184,70659355608,46710806128,61516484024,400,31140538754,63747743788,12397792924,1027409832,20448289838,778513569,778513569]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar104,lp1564cf3ccar114],[2,9061328232,2261141422,370720508,90995682697,62432834662,43114813494,3892563839,30758242012,200,15570269377,39659007584,6198896462,513704916,10224144919,11677703535,778513569]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar102,lp1564cf3ccar115,lp1564cf3ccar116,lp1564cf3ccar106],[4200,19028789287200,4748396986200,778513066800,198270372921685,146027013365010,64592308225200,420000,11226861361800,70445788949860,67920460166630,13819274406040,1078780323600,400795917920,1142831848237,492046646663,95946218407670]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar115,lp1564cf3ccar107],[20,90613282320,22611414220,3707205080,1025975016460,431148114910,307582420120,2000,77851497110,155702693770,162277249415,467866656765,61988964620,5137049160,102241449190,2003,7785133687]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar115,lp1564cf3ccar110],[22,99674610552,24872555642,4077925588,1257861987437,616694960072,450907541364,171272941114,338340662132,2200,171272963147,412893676354,68187861082,5650754076,112465594109,2335540707,6228108552]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar71,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar111],[4,18122656464,4522282844,741441016,163674299642,86229626988,14255354242,61516484024,400,10380180920,14255358248,16885180506,63747743788,12397792924,1027409832,3563109332,259504523]⟩]
private theorem lp1564cf3ccak6:FQ.allOk 16 lp1564cf3ccac6=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac7:List FQ.C:=[⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar115,lp1564cf3ccar117,lp1564cf3ccar106],[40,181226564640,45222828440,7414410160,1972265553485,69116118200,1020918342340,615164840240,4000,106922489160,508072986720,565441880900,123977929240,10274098320,366664567,15203606813,485441369750]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar117,lp1564cf3ccar107],[40,181226564640,45222828440,7414410160,2051950193160,862296229820,615164840240,4000,155702753860,311405387540,324554518860,935733613980,123977929240,10274098320,204482898380,2003,15570269377]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar112],[8,36245312928,9044565688,1482882032,327348599284,172459253976,62281069496,123032968048,800,10380180920,62281077508,33770361012,114485488404,24795585848,2054819664,40896579676,259504523]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar115,lp1564cf3ccar118],[22,99674610552,24872555642,4077925588,949514507401,450907541364,171272941114,338340662132,2200,171272963147,104546196318,308347480036,68187861082,5650754076,112465594109,2335540707,6228108552]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar115,lp1564cf3ccar119,lp1564cf3ccar106],[480,2174718775680,542673941280,88972921920,21538681688000,1133465554660,13619344721250,7381978082880,48000,1283069869920,5792803704380,6633266502670,1487735150880,123289179840,95621615682,15203606813,8257873527080]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar119,lp1564cf3ccar107],[120,543679693920,135668485320,22243230480,6155850379180,2586888809640,1845494520720,12000,467108101340,934216162620,973663436400,2807200962120,371933787720,30822294960,613448695140,2003,46710802122]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar115,lp1564cf3ccar110],[22,99674610552,24872555642,4077925588,949514507401,450907541364,171272941114,338340662132,2200,171272963147,104546196318,308347480036,68187861082,5650754076,112465594109,2335540707,6228108552]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar111],[4,18122656464,4522282844,741441016,163674299642,86229626988,31140534748,61516484024,400,10380180920,31140538754,16885180506,46862563282,12397792924,1027409832,20448289838,259504523]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar115,lp1564cf3ccar120,lp1564cf3ccar106],[1040,4711890680640,1175793539440,192774664160,46565786278580,1797019073200,30192742535960,15994285846240,104000,2779984718160,13209897654720,14701488903400,3223426160240,267126556320,222383774124,15203606813,18398846202440]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar120,lp1564cf3ccar107],[240,1087359387840,271336970640,44486460960,17926102842840,11228804168960,5173777619280,3690989041440,24000,934216122560,1868432325240,7561728957280,743867575440,61644589920,1226897390280,2003,93421604244]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar109],[2,9061328232,2261141422,370720508,79242104591,43114813494,15570267374,30758242012,200,7785135690,15570269377,8442590253,23431281641,6198896462,513704916,10224144919,778513569]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar102,lp1564cf3ccar121,lp1564cf3ccar116,lp1564cf3ccar106],[3580,16219777535280,4047443145380,663589709320,159505500846705,131164374122230,55057253201480,358000,9569562779820,56672573695800,56207069032730,11343921765820,919531799640,123948549420,1142831848237,250707440273,82381355229900]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar121,lp1564cf3ccar107],[20,90613282320,22611414220,3707205080,1493841713285,935733413680,431148134940,307582420120,2000,77851477080,155702693770,630143946240,61988964620,5137049160,102241449190,2003,7785133687]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar121,lp1564cf3ccar110],[20,90613282320,22611414220,3707205080,1155188601205,624328346620,431148134940,155702673740,307582420120,2000,155702693770,396590075840,61988964620,5137049160,102241449190,2335540707,5449594983]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar121,lp1564cf3ccar122,lp1564cf3ccar106],[60,271839846960,67834242660,11121615240,2573724852815,103674177300,1998485654910,922747260360,6000,160383733740,762109480080,848162821350,185966893860,15411147480,15936935947,7418471123,1189770227520]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar121,lp1564cf3ccar118],[20,90613282320,22611414220,3707205080,1155188601205,624328346620,431148134940,155702673740,307582420120,2000,155702693770,396590075840,61988964620,5137049160,102241449190,2335540707,5449594983]⟩]
private theorem lp1564cf3ccak7:FQ.allOk 16 lp1564cf3ccac7=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac8:List FQ.C:=[⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar121,lp1564cf3ccar119,lp1564cf3ccar106],[360,1631039081760,407005455960,66729691440,15516533828120,770414486260,11768359795770,5536483562160,36000,962302402440,4424287458020,5014792216870,1115801363160,92466884880,95621615682,7418471123,6990251942660]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar119,lp1564cf3ccar107],[120,543679693920,135668485320,22243230480,8963051341300,5614401924240,2586888809640,1845494520720,12000,467108101340,934216162620,3780864398520,371933787720,30822294960,613448695140,2003,46710802122]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar121,lp1564cf3ccar120,lp1564cf3ccar106],[800,3624531292800,904456568800,148288203200,34365787845020,1382322364000,26646475398800,12303296804800,80000,2138449783200,10161459734400,11308837618000,2479558584800,205481966400,222383774124,7418471123,15863603033600]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar81,lp1564cf3ccar72,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar85,lp1564cf3ccar121,lp1564cf3ccar110],[20,90613282320,22611414220,3707205080,843024427895,431148134940,155702673740,307582420120,2000,155702693770,84425902530,312164173310,61988964620,5137049160,102241449190,2335540707,5449594983]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar71,lp1564cf3ccar72,lp1564cf3ccar96,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar123,lp1564cf3ccar100],[8,36245312928,9044565688,1482882032,309285998655,57382028394,26730614278,123032968048,800,35550455218,55758518585,31140542760,285581947311,50056234648,2054819664,293994698,5346124458]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar81,lp1564cf3ccar71,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar123,lp1564cf3ccar85,lp1564cf3ccar103],[4,18122656464,4522282844,741441016,101393214122,117370169748,29825625622,61516484024,400,79318015168,29825629628,1314909126,30929774101,1027409832,1038018092,19133380712,94888286548]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar101,lp1564cf3ccar68,lp1564cf3ccar81,lp1564cf3ccar71,lp1564cf3ccar72,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar108],[2,9061328232,2261141422,370720508,87027240281,27544542114,15646141945,30758242012,200,23355407070,5270251890,75872568,15494396809,733329134,6198896462,513704916,778513569]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar115,lp1564cf3ccar116,lp1564cf3ccar106],[40,181226564640,45222828440,7414410160,1997315298355,1057214000350,615164840240,4000,106922489160,711946143500,667378459290,200397958960,123977929240,10274098320,8832419451,6737851929,773972075370]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar71,lp1564cf3ccar97,lp1564cf3ccar98,lp1564cf3ccar99,lp1564cf3ccar121,lp1564cf3ccar116,lp1564cf3ccar106],[10,45306641160,11305707110,1853602540,458846902105,330546645970,153791210060,1000,26730622290,163265836790,159484265280,20658091570,30994482310,2568524580,2944139817,948428028,215574067470]⟩,⟨[lp1564cf3ccar62,lp1564cf3ccar63,lp1564cf3ccar77,lp1564cf3ccar78,lp1564cf3ccar64,lp1564cf3ccar79,lp1564cf3ccar65,lp1564cf3ccar66,lp1564cf3ccar67,lp1564cf3ccar124,lp1564cf3ccar82,lp1564cf3ccar91,lp1564cf3ccar83,lp1564cf3ccar84,lp1564cf3ccar100,lp1564cf3ccar125,lp1564cf3ccar126],[4,18122656464,4522282844,741441016,108253525681,15020252728,61516484024,400,440992047,192990934768,8819832928,6346351450,1027409832,104979735272,2673062229,157440479550,13365311145]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar91,lp1564cf3ccar133,lp1564cf3ccar85,lp1564cf3ccar134],[6,6783424266,1112161524,27546771860,60178454104,75971125522,16303600514,600,4671081414,46710808131,27183984696,169930830184,114785579944,36950831369,1541114748,30672434757,109725216776]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar91,lp1564cf3ccar133,lp1564cf3ccar89,lp1564cf3ccar84,lp1564cf3ccar134],[6,6783424266,1112161524,87725225964,75971125522,16303600514,600,4671081414,93421616262,27183984696,169930830184,54607125840,36950831369,1541114748,16038373374,60178454104,109725216776]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar81,lp1564cf3ccar136,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar91,lp1564cf3ccar133,lp1564cf3ccar134],[6,6783424266,1112161524,87725225964,75971125522,16303600514,600,4671081414,1166415410,16038373374,60178454104,27183984696,169930830184,54607125840,36950831369,1541114748,109725216776]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar81,lp1564cf3ccar136,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar137,lp1564cf3ccar138,lp1564cf3ccar139],[6,6783424266,1112161524,87725225964,75971125522,16303600514,600,4671081414,1166415410,16038373374,60178454104,27183984696,169930830184,54607125840,959514791,1541114748,109725216776]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar70,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar141,lp1564cf3ccar142,lp1564cf3ccar143,lp1564cf3ccar144],[3,13591992348,13773385930,30089227052,37985562761,8151800257,300,2335540707,8019186687,63014408645,54862608388,57392789972,-1919029582,38351794032,3391712133,556080762,770557374]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar132,lp1564cf3ccar141,lp1564cf3ccar145,lp1564cf3ccar146,lp1564cf3ccar147,lp1564cf3ccar90],[6,27183984696,6783424266,1112161524,137271988636,169903670880,75971125522,16303600514,600,4671081414,16038373374,114785579944,76703588064,-959514791,1541114748,109725216776,93421616262]⟩]
private theorem lp1564cf3ccak8:FQ.allOk 16 lp1564cf3ccac8=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac9:List FQ.C:=[⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar132,lp1564cf3ccar141,lp1564cf3ccar148,lp1564cf3ccar76,lp1564cf3ccar149,lp1564cf3ccar90,lp1564cf3ccar150,lp1564cf3ccar151],[1,4530664116,1130570711,17444131268,44620878994,15379121006,100,778513569,2673062229,29999997000,12783931344,-1518552508,185360254,256852458,15570269377,23722069634,8151800257]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar132,lp1564cf3ccar141,lp1564cf3ccar148,lp1564cf3ccar76,lp1564cf3ccar149,lp1564cf3ccar90,lp1564cf3ccar152],[2,9061328232,2261141422,29241741988,53090659816,7036172378,23722069634,200,1557027138,5346124458,18202375280,25567862688,8823929801,370720508,513704916,31140538754,54862608388]⟩]
private theorem lp1564cf3ccak9:FQ.allOk 16 lp1564cf3ccac9=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac10:List FQ.C:=[⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar133,lp1564cf3ccar139,lp1564cf3ccar85,lp1564cf3ccar154],[10,11305707110,1853602540,141440763868,76415054148,71647108076,102736173178,51055036882,1000,7785135690,77851346885,45306641160,187688572872,95779822472,2568524580,63463514500,51120724595,71647108076]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar155,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar133,lp1564cf3ccar139,lp1564cf3ccar89,lp1564cf3ccar84,lp1564cf3ccar154],[15,16958560665,2780403810,326783727024,29619315229,154104259767,76582555323,1500,11677703535,77851346885,67959961740,281532859308,29047152486,3852786870,95195271750,40095933435,36771234337,107470662114]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar91,lp1564cf3ccar133,lp1564cf3ccar154],[30,33917121330,5560807620,711661759020,56140021128,20675661154,173472956558,270130410834,191243219346,3000,23355407070,80191866870,155702693770,135919923480,410753283816,47597635875,7705573740,329175650328]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar130,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar156,lp1564cf3ccar157,lp1564cf3ccar138,lp1564cf3ccar158],[3,3391712133,556080762,33181714471,63624477317,37026047970,9111315048,300,2335540707,8019186687,15570269377,13591992348,31062321495,37984461431,24681584425,12691725004,770557374,15570269377]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar81,lp1564cf3ccar136,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar75,lp1564cf3ccar159,lp1564cf3ccar160,lp1564cf3ccar161,lp1564cf3ccar162],[3,13591992348,43862612982,37985562761,8151800257,300,2335540707,583207705,8019186687,30089227052,71373422744,27303562920,-1919029582,3391712133,556080762,27431304194,770557374,27431304194]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar81,lp1564cf3ccar136,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar163,lp1564cf3ccar164,lp1564cf3ccar76,lp1564cf3ccar165,lp1564cf3ccar162],[3,13591992348,43862612982,37985562761,8151800257,300,2335540707,583207705,8019186687,30089227052,71373422744,27303562920,-1919029582,27431304194,3391712133,556080762,770557374,27431304194]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar81,lp1564cf3ccar136,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar166,lp1564cf3ccar164,lp1564cf3ccar167,lp1564cf3ccar168,lp1564cf3ccar162],[3,13591992348,43862612982,37985562761,8151800257,300,2335540707,583207705,8019186687,30089227052,71373422744,27303562920,-1919029582,27431304194,3391712133,556080762,770557374,27431304194]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar70,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar169,lp1564cf3ccar170,lp1564cf3ccar171,lp1564cf3ccar172,lp1564cf3ccar162,lp1564cf3ccar173],[6,27546771860,91990543689,31812089585,75971125522,16303600514,600,4671081414,16038373374,46710808131,114785579944,-3838059164,6783424266,1112161524,12885034752,1541114748,15601159530,-27183984696]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar64,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar81,lp1564cf3ccar136,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar169,lp1564cf3ccar170,lp1564cf3ccar172,lp1564cf3ccar162,lp1564cf3ccar174,lp1564cf3ccar175,lp1564cf3ccar176],[3,43862612982,37985562761,8151800257,300,2335540707,583207705,8019186687,30089227052,27303562920,-1919029582,3391712133,556080762,770557374,27431304194,-1911853260,4530664116,19630724429]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar69,lp1564cf3ccar70,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar170,lp1564cf3ccar172,lp1564cf3ccar174,lp1564cf3ccar175,lp1564cf3ccar177,lp1564cf3ccar178],[3,13773385930,30089227052,37985562761,8151800257,300,2335540707,8019186687,63014408645,54862608388,57392789972,-1919029582,556080762,770557374,-1911853260,4530664116,3391712133,4408867632]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar35,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar70,lp1564cf3ccar130,lp1564cf3ccar132,lp1564cf3ccar140,lp1564cf3ccar169,lp1564cf3ccar170,lp1564cf3ccar172,lp1564cf3ccar162,lp1564cf3ccar179],[6,27546771860,91990543689,31812089585,75971125522,16303600514,600,4671081414,16038373374,46710808131,14298949944,114785579944,-3838059164,6783424266,1112161524,1541114748,15601159530,12885034752]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar129,lp1564cf3ccar24,lp1564cf3ccar18,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar180,lp1564cf3ccar181,lp1564cf3ccar182,lp1564cf3ccar183,lp1564cf3ccar75,lp1564cf3ccar184],[6,27183984696,1112161524,492541732641,84461728243,38151792257,600,4671081414,16038373374,31140538754,124162151466,211624682815,69292331011,172988698497,-100432869765,44610746586,6783424266,1541114748]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar81,lp1564cf3ccar155,lp1564cf3ccar131,lp1564cf3ccar180,lp1564cf3ccar182,lp1564cf3ccar145,lp1564cf3ccar146,lp1564cf3ccar185,lp1564cf3ccar186],[6,27183984696,6783424266,1112161524,15898891766,18366200584,4549434072,600,4671081414,16038373374,20448289838,88650684744,43862645982,-82677136404,12820007943,1541114748,186194997786,158124987222]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar136,lp1564cf3ccar131,lp1564cf3ccar182,lp1564cf3ccar145,lp1564cf3ccar146,lp1564cf3ccar89,lp1564cf3ccar187],[10,45306641160,11305707110,1853602540,237220586340,18713340376,90043470278,63747739782,1000,7785135690,110693682898,45009010872,91611120112,-109725216776,16688344811,2568524580,26730622290,109725216776]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar24,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar131,lp1564cf3ccar180,lp1564cf3ccar182,lp1564cf3ccar188,lp1564cf3ccar75,lp1564cf3ccar159,lp1564cf3ccar165],[30,135919923480,885134715578,56140021128,20675661154,96657454276,17770262788,3000,23355407070,80191866870,155702693770,274833360336,173472956558,-329175650328,50065034433,33917121330,5560807620,7705573740]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar180,lp1564cf3ccar182,lp1564cf3ccar141,lp1564cf3ccar148,lp1564cf3ccar76,lp1564cf3ccar149,lp1564cf3ccar189,lp1564cf3ccar90,lp1564cf3ccar190,lp1564cf3ccar84],[4,18122656464,4522282844,25876326948,28909282996,400,3114054276,10692248916,16303600514,-16303600514,18528524348,2077590225,741441016,1027409832,157169312044,62281077508,111191835050,54785585944]⟩]
private theorem lp1564cf3ccak10:FQ.allOk 17 lp1564cf3ccac10=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac11:List FQ.C:=[⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar136,lp1564cf3ccar131,lp1564cf3ccar182,lp1564cf3ccar148,lp1564cf3ccar76,lp1564cf3ccar149,lp1564cf3ccar89,lp1564cf3ccar187,lp1564cf3ccar53,lp1564cf3ccar191],[4,18122656464,4522282844,32274720036,29241763988,400,3114054276,59248145460,3032932048,40387116120,-45761420748,6207504415,741441016,1027409832,10692248916,45761420748,9356670188,94888234536]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar135,lp1564cf3ccar182,lp1564cf3ccar141,lp1564cf3ccar148,lp1564cf3ccar76,lp1564cf3ccar149,lp1564cf3ccar187,lp1564cf3ccar192,lp1564cf3ccar84,lp1564cf3ccar193],[24,108735938784,27133697064,587149822076,350901167856,369098904144,2400,15120242684,338045635328,-151202402804,4409546648,68086556911,4448646096,6164458992,169022817664,560690587292,719999928000,3564082972]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar194,lp1564cf3ccar155,lp1564cf3ccar132,lp1564cf3ccar195,lp1564cf3ccar182,lp1564cf3ccar196,lp1564cf3ccar141,lp1564cf3ccar197,lp1564cf3ccar75,lp1564cf3ccar198,lp1564cf3ccar199],[12,54367969392,2224323048,318610636380,123210717933,184549452072,1200,1322976141,35550455218,192831497038,185358520234,561944015060,32904502936,535861125312,-101060449248,13566848532,3082229496,8019186687]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar129,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar81,lp1564cf3ccar131,lp1564cf3ccar132,lp1564cf3ccar195,lp1564cf3ccar196,lp1564cf3ccar197,lp1564cf3ccar75,lp1564cf3ccar198,lp1564cf3ccar85,lp1564cf3ccar200,lp1564cf3ccar201],[8,36245312928,1482882032,81933806801,112828828473,123032968048,800,62281077508,48166987212,61076174577,37609609491,65214402056,-12148420064,9044565688,2054819664,40896579676,166309903986,6228108552]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar81,lp1564cf3ccar132,lp1564cf3ccar182,lp1564cf3ccar141,lp1564cf3ccar197,lp1564cf3ccar75,lp1564cf3ccar198,lp1564cf3ccar85,lp1564cf3ccar202,lp1564cf3ccar203,lp1564cf3ccar204],[2,9061328232,370720508,3014390642,56544188090,30758242012,200,15570269377,59999994000,27614639482,80797141652,-10822240706,2261141422,513704916,10224144919,19829503792,778513569,35399771166]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar129,lp1564cf3ccar205,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar81,lp1564cf3ccar195,lp1564cf3ccar182,lp1564cf3ccar206,lp1564cf3ccar141,lp1564cf3ccar197,lp1564cf3ccar75,lp1564cf3ccar198,lp1564cf3ccar85,lp1564cf3ccar207,lp1564cf3ccar208,lp1564cf3ccar84],[2,9061328232,370720508,24768794283,30758242012,200,15570269377,23599843438,63014394624,4006,57197294208,-10822240706,2261141422,513704916,10224144919,21557406747,778513569,97127672127]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar81,lp1564cf3ccar132,lp1564cf3ccar195,lp1564cf3ccar182,lp1564cf3ccar141,lp1564cf3ccar197,lp1564cf3ccar75,lp1564cf3ccar198,lp1564cf3ccar85,lp1564cf3ccar209,lp1564cf3ccar210],[2,9061328232,370720508,33119245684,76536439762,30758242012,200,15570269377,136536433762,44360209284,125295496168,98718017888,-18607376396,2261141422,513704916,10224144919,15570267374,1557027138]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar205,lp1564cf3ccar24,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar68,lp1564cf3ccar194,lp1564cf3ccar155,lp1564cf3ccar132,lp1564cf3ccar195,lp1564cf3ccar182,lp1564cf3ccar196,lp1564cf3ccar141,lp1564cf3ccar211,lp1564cf3ccar212],[3,13591992348,3391712133,556080762,2481540597,63422764089,46137363018,300,8019186687,2335540707,15570269377,94255733860,18272476654,41582701292,10899187963,48427290000,9226738938,770557374]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar205,lp1564cf3ccar24,lp1564cf3ccar65,lp1564cf3ccar74,lp1564cf3ccar68,lp1564cf3ccar194,lp1564cf3ccar155,lp1564cf3ccar132,lp1564cf3ccar195,lp1564cf3ccar182,lp1564cf3ccar196,lp1564cf3ccar141,lp1564cf3ccar138,lp1564cf3ccar213],[3,13591992348,3391712133,556080762,2481540597,63422764089,46137363018,300,8019186687,2335540707,15570269377,94255733860,18272476654,41582701292,10899187963,48427290000,770557374,9226738938]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar195,lp1564cf3ccar180,lp1564cf3ccar182,lp1564cf3ccar196,lp1564cf3ccar214,lp1564cf3ccar173,lp1564cf3ccar215],[24,27133697064,4448646096,658840201298,42844450787,235466507491,12148644115,2400,18684325656,64153493496,124562155016,28768917813,60741876269,-98997277846,75968922862,-114991813472,-108735938784,6164458992]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar195,lp1564cf3ccar180,lp1564cf3ccar182,lp1564cf3ccar196,lp1564cf3ccar174,lp1564cf3ccar175,lp1564cf3ccar215],[24,27133697064,4448646096,658840201298,42844450787,235466507491,12148644115,2400,18684325656,64153493496,124562155016,28768917813,60741876269,-98997277846,75968922862,-78746500544,36245312928,6164458992]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar128,lp1564cf3ccar129,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar182,lp1564cf3ccar196,lp1564cf3ccar216,lp1564cf3ccar179,lp1564cf3ccar215],[3,3391712133,556080762,71166175902,8951671075,28768917813,3996619807,37026047970,9111315048,300,2335540707,8019186687,15570269377,-19566889184,16688344811,781984336,13591992348,770557374]⟩]
private theorem lp1564cf3ccak11:FQ.allOk 17 lp1564cf3ccac11=true:=by decide +kernel
@[reducible] private noncomputable def lp1564cf3ccac12:List FQ.C:=[⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar131,lp1564cf3ccar140,lp1564cf3ccar75,lp1564cf3ccar159,lp1564cf3ccar217,lp1564cf3ccar161,lp1564cf3ccar218],[15,67959961740,355830879510,28070010564,10337830577,86736478279,135065205417,95621609673,1500,11677703535,40095933435,77851346885,137416680168,100130068866,16958560665,2780403810,41146956291,3852786870,41146956291]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar131,lp1564cf3ccar140,lp1564cf3ccar219,lp1564cf3ccar164,lp1564cf3ccar76,lp1564cf3ccar165,lp1564cf3ccar218],[15,67959961740,355830879510,28070010564,10337830577,86736478279,135065205417,95621609673,1500,11677703535,40095933435,77851346885,137416680168,100130068866,41146956291,16958560665,2780403810,3852786870,41146956291]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar63,lp1564cf3ccar64,lp1564cf3ccar6,lp1564cf3ccar24,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar131,lp1564cf3ccar140,lp1564cf3ccar220,lp1564cf3ccar164,lp1564cf3ccar167,lp1564cf3ccar168,lp1564cf3ccar218],[15,67959961740,355830879510,28070010564,10337830577,86736478279,135065205417,95621609673,1500,11677703535,40095933435,77851346885,137416680168,100130068866,41146956291,16958560665,2780403810,3852786870,41146956291]⟩,⟨[lp1564cf3ccar127,lp1564cf3ccar64,lp1564cf3ccar24,lp1564cf3ccar35,lp1564cf3ccar153,lp1564cf3ccar65,lp1564cf3ccar80,lp1564cf3ccar74,lp1564cf3ccar67,lp1564cf3ccar68,lp1564cf3ccar155,lp1564cf3ccar130,lp1564cf3ccar132,lp1564cf3ccar221,lp1564cf3ccar222,lp1564cf3ccar223,lp1564cf3ccar171,lp1564cf3ccar224,lp1564cf3ccar218],[3,68482417101,2464330286,2858743288,15632049683,37026047970,9111315048,300,2335540707,8019186687,15570269377,13591992348,2683758801,9441258229,3391712133,556080762,37644836436,770557374,7800579765]⟩]
private theorem lp1564cf3ccak12:FQ.allOk 18 lp1564cf3ccac12=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay71PriceProofF3263x59:Rules53 .f 32 ⟨30000003000,14620881994,-29999997000,6074210032,17647859602,23722053634,-2077590225,0,4530664116,5000,778513569,2673062229,-12783931344,100,1130570711,185360254,256852458⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1564cf3ccak5 0 ζ h.q.hc h.q.he.1 h.q.hr h.bi h.cz h.pay.pos h.pay.pole.1 un ur ezr erz kz l0 x0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pos ezr erz az hz.hw t0 y0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.so h.cz h.limit h.pay.pos ut t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d0x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d0x0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1564cf3ccak0 0 d0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pos ezr erz az hz.hw t0 y0 d1x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 0 d1x0 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ezr erz az hz.hw t0 y0 d0x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr t0 y0 d0x0 d1x0 d1x1
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit h.pay.pos ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67plus with d2x0|d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr erz t0 y0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 11 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut ezr hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d2x0)
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hr h.bi h.cz h.pay.pole.1 un ezr hz.hw t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 12 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit h.pay.pole.1 ut ezr erz t0 y0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 14 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 0 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 6 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
     ·rcases h.zero67plus with d3x0|d3x0|d3x0|d3x0|⟨d3x0,d3x1⟩|d3x0|d3x0|d3x0
      ·exact False.elim (FQ.f1 lp1564cf3ccak0 1 d1x0 d3x0)
      ·exact False.elim (FQ.f3 lp1564cf3ccak1 0 d1x1 d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.pay.pole.1 un ezr t0 y0 d1x3 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.bi h.cz h.limit ut erz t0 y0 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 10 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x1
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz ut erz hz.hw t0 y0 d1x0 d1x3 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak7 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz hz.hw t0 y0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak6 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.1 h.q.hv.2 h.q.hr h.bi h.cz h.limit ut erz t0 y0 d1x0 d3x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·rcases splitGap53 h.q.hp (by decide) (3) with d2x0|d2x0
     ·exact False.elim (FQ.f6 lp1564cf3ccak2 0 h.q.hv.1 ez kwz tf d2x0)
     ·rcases splitMultiple53 hb0 (by decide) (-2) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1564cf3ccak5 1 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1564cf3ccak5 2 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos ut kwz y0 d0x0 d1x0 d2x0 d3x0
    ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (3) with d3x0|d3x0
      ·exact False.elim (FQ.f6 lp1564cf3ccak2 0 h.q.hv.1 ez kwz tf d3x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1564cf3ccak5 3 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.so h.cz h.pay.pos kwz y0 d0x0 d1x0 d2x0 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 9 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hv.2 h.bi h.cz h.pay.pos uk kwz tf y0 d0x0 d1x1 d2x0 d2x2
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    rcases h.neg hz with d1x0|⟨d1x0,d1x1⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1564cf3ccak5 4 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 tf y0 d0x0 d0x3 d0x5 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp1564cf3ccak5 5 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d0x0 d0x5 d1x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases hf with d0x0|d0x0
   ·rcases h.fix with d1x0|⟨d1x0,d1x1,d1x2⟩
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 0 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.ha h.bi h.so h.cz h.pay.pos ut cm hg ie z0x1 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos ut cm hg ie z0x0 z0x1 d1x0 d2x0
    ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 0 d1x0 d2x0)
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 1 ζ h.q.hL h.q.hX h.q.he.1 h.q.ha h.bi h.so h.cz h.pay.pos av cm hg ie z0x1 d0x0 d1x0 d1x1 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 11 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos um cm hg ie z0x0 z0x1 d1x0 d1x1 d3x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 2 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 12 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d1x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 13 ζ h.q.hL h.q.hX h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 3 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm hg ie gr hw z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1564cf3ccak12 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL hX wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 4 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk hL hX wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1564cf3ccak12 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 5 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1564cf3ccak12 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax2 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 6 ζ h.q.hc h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv hg ie hk wax0 wax1 wax2 wax3 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 14 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk g0x0 wax0 wax1 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f18 lp1564cf3ccak12 3 ζ h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av cm ie hs lmu xmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp1564cf3ccak0 2 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 7 ζ h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur ie hk lmu xmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 8 ζ h.q.he.1 h.bi h.so h.cz h.pay.pos um ut uv ie hk lmu xmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 9 ζ h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 un ur ie hk xmu y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 10 ζ h.q.he.1 h.q.hi h.q.hr h.bi h.so h.cz h.pay.pos h.pay.pole.1 ur cm ie hk lmu xmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lp1564cf3ccak3 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp1564cf3ccak3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 11 ζ h.q.hc h.q.hX h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie la hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp1564cf3ccak3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 12 ζ h.q.hc h.q.hL h.q.hX h.q.hv.1 h.q.ha h.bi h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak8 15 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 13 ζ h.q.hc h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 d1x1 d1x2
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 14 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 av hg la high.eq wax0 wax1 wax2 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp1564cf3ccak4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp1564cf3ccak4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.uCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·rcases h.vCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4,d3x5⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak10 15 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 la high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact False.elim (FQ.f6 lp1564cf3ccak2 1 h.q.he.2 hg high.eq wax0 d2x0 d3x1 d3x3)
      ·rcases step53 w (42) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak9 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp1564cf3ccak9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.bi h.so h.cz h.pay.pos h.pay.pole.1 ie g0x0 wax0 wax1 wax2 d1x0 d3x0
     ·rcases step53 k (21) with d2x0|d2x0
      ·rcases step53 e (0) with d3x0|d3x0
       ·exact False.elim (FQ.f9 lp1564cf3ccak4 2 h.q.hv.1 h.b0 h.so hg ie high.eq wax0 d1x2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 0 ζ h.q.hc h.q.hL h.bi h.so h.cz h.pay.pos um uv hg high.eq wax0 wax1 wax2 d1x1 d1x2 d2x0 d3x0
      ·rcases h.fix with d3x0|⟨d3x0,d3x1,d3x2⟩
       ·exact False.elim (FQ.f1 lp1564cf3ccak0 0 d1x1 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.bi h.cz h.pay.pos um high.eq g0x0 wax0 wax1 wax2 d1x2 d2x0 d3x1 d3x2
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
     ·exact False.elim (FQ.f1 lp1564cf3ccak0 0 d0x0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 2 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 wax1 wax2 d1x1
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp1564cf3ccak4 3 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 3 ζ h.q.hc h.q.hX h.q.hv.1 h.q.ha h.bi h.cz ut hg ie lm high.w2 wax0 wax1 wax2 d0x0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 4 ζ h.q.hc h.q.hX h.q.he.1 h.q.hi h.bi h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 5 ζ h.q.hc h.q.hX h.q.he.2 h.bi h.cz ut lm high.eq high.w5 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0
     ·exact False.elim (FQ.f6 lp1564cf3ccak2 2 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 6 ζ h.q.hc h.q.hX h.q.he.1 h.q.hv.1 h.bi h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 7 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 8 ζ h.q.hc h.q.hL h.q.hX h.q.he.2 h.q.hv.1 h.bi h.cz h.pay.pole.1 h.pay.floor av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 9 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 10 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.bi h.so h.cz h.pay.pos h.pay.pole.1 av lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f17 lp1564cf3ccak11 11 ζ h.q.hL h.q.hX h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.bi h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay71PriceProofF3263x59

section ProofsLocalPay72PriceProofF3263x74
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp9af86b1224r0:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp9af86b1224r1:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp9af86b1224r2:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lp9af86b1224r3:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lp9af86b1224r4:FQ.R:=.le (.add (.sub (.v 0) (.mul (2) (.v 1))) (.k 1)) (.v 2)
private noncomputable def lp9af86b1224r5:FQ.R:=.le (.v 2) (.sub (.v 0) (.mul (2) (.v 1)))
private noncomputable def lp9af86b1224r6:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp9af86b1224r7:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp9af86b1224r8:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp9af86b1224r9:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lp9af86b1224r10:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp9af86b1224r11:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp9af86b1224r12:FQ.R:=.le (.k 32) (.v 1)
private noncomputable def lp9af86b1224r13:FQ.R:=.eq (.v 2) (.sub (.add (.mul (2) (.v 1)) (.v 3)) (.v 4))
private noncomputable def lp9af86b1224r14:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 4)) (.v 2))) (.mul (5) (.k 32))
private noncomputable def lp9af86b1224r15:FQ.R:=.eq (.v 3) (.k 1)
private noncomputable def lp9af86b1224r16:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 5)) (.v 2))
private noncomputable def lp9af86b1224r17:FQ.R:=.le (.sub (.v 4) (.v 0)) (.mul (2) (.k 11))
private noncomputable def lp9af86b1224r18:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp9af86b1224r19:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def lp9af86b1224r20:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp9af86b1224r21:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp9af86b1224r22:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp9af86b1224r23:FQ.R:=.le (.sub (.v 3) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp9af86b1224r24:FQ.R:=.le (.v 2) (.sub (.add (.mul (2) (.v 3)) (.v 1)) (.mul (4) (.v 4)))
private noncomputable def lp9af86b1224r25:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 3)) (.v 2)) (.k 1)) (.v 0)) (.v 5)) (.sub (.add (.mul (3) (.v 0)) (.v 4)) (.mul (2) (.v 1)))
private noncomputable def lp9af86b1224r26:FQ.R:=.eq (.v 4) (.k 1)
private noncomputable def lp9af86b1224r27:FQ.R:=.eq (.v 5) (.k 1)
private noncomputable def lp9af86b1224r28:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp9af86b1224r29:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp9af86b1224r30:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp9af86b1224r31:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9af86b1224r32:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lp9af86b1224r33:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp9af86b1224r34:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp9af86b1224r35:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lp9af86b1224r36:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lp9af86b1224r37:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (3) (.k 32))
private noncomputable def lp9af86b1224r38:FQ.R:=.le (.v 7) (.k 28)
private noncomputable def lp9af86b1224r39:FQ.R:=.le (.add (.v 2) (.v 1)) (.k 1)
private noncomputable def lp9af86b1224r40:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp9af86b1224r41:FQ.R:=.le (.add (.sub (.mul (4) (.v 1)) (.mul (3) (.v 2))) (.v 4)) (.sub (.mul (2) (.v 5)) (.v 6))
private noncomputable def lp9af86b1224r42:FQ.R:=.le (.k 32) (.v 7)
private noncomputable def lp9af86b1224r43:FQ.R:=.eq (.v 6) (.sub (.add (.mul (2) (.v 7)) (.v 3)) (.v 8))
private noncomputable def lp9af86b1224r44:FQ.R:=.eq (.mul (4) (.add (.sub (.v 5) (.v 8)) (.v 6))) (.mul (5) (.k 32))
private noncomputable def lp9af86b1224r45:FQ.R:=.le (.sub (.v 8) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp9af86b1224r46:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 3))) (.v 2)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp9af86b1224r47:FQ.R:=.le (.add (.v 3) (.v 0)) (.v 7)
private noncomputable def lp9af86b1224r48:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 1)) (.v 8))
private noncomputable def lp9af86b1224r49:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 8)) (.v 5))) (.mul (5) (.k 32))
private noncomputable def lp9af86b1224r50:FQ.R:=.le (.v 8) (.k 22)
private noncomputable def lp9af86b1224r51:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 8) (.v 7))
private noncomputable def lp9af86b1224r52:FQ.R:=.eq (.v 3) (.sub (.add (.mul (2) (.v 4)) (.v 5)) (.v 6))
private noncomputable def lp9af86b1224r53:FQ.R:=.eq (.v 4) (.k 32)
private noncomputable def lp9af86b1224r54:FQ.R:=.eq (.mul (4) (.add (.sub (.v 7) (.v 6)) (.v 3))) (.mul (6) (.k 32))
private noncomputable def lp9af86b1224r55:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.v 0)) (.v 5))
private noncomputable def lp9af86b1224r56:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 7)) (.mul (4) (.v 3))) (.v 5)) (.v 0))) (.mul (15) (.v 0))) (.mul (42) (.v 2))) (.k 31)) (.mul (15) (.v 5))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 6)) (.v 3)) (.k 1)) (.v 0)) (.v 5)))) (.mul (2) (.v 8))
private noncomputable def lp9af86b1224r57:FQ.R:=.le (.sub (.v 6) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp9af86b1224r58:FQ.R:=.le (.v 8) (.k 53)
private noncomputable def lp9af86b1224r59:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-27785437411) (.v 2))) (.mul (7891783772) (.v 3))) (.mul (15095706379) (.sub (.v 4) (.v 5)))) (.mul (-22987474151) (.v 6))) (.mul (-2964433299) (.sub (.v 7) (.v 5)))) (.mul (4930306653) (.v 8))) (.mul (407920485) (.v 9))) (.mul (2306089109) (.v 10))) (.mul (100) (.v 11))) (.mul (642318076) (.v 12))) (.mul (273905925) (.v 13))) (.k 0)
private noncomputable def lp9af86b1224r60:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp9af86b1224r61:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp9af86b1224r62:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp9af86b1224r63:FQ.R:=.le (.k 0) (.v 9)
private noncomputable def lp9af86b1224r64:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp9af86b1224r65:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp9af86b1224r66:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9af86b1224r67:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp9af86b1224r68:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp9af86b1224r69:FQ.R:=.eq (.add (.sub (.v 3) (.v 4)) (.v 7)) (.k 0)
private noncomputable def lp9af86b1224r70:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp9af86b1224r71:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp9af86b1224r72:FQ.R:=.le (.neg (.k 32)) (.v 12)
private noncomputable def lp9af86b1224r73:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp9af86b1224r74:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp9af86b1224r75:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp9af86b1224r76:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp9af86b1224r77:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp9af86b1224r78:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp9af86b1224r79:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (32) (.neg (.k 2)))
private noncomputable def lp9af86b1224r80:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9af86b1224r81:FQ.R:=.le (.mul (32) (.add (.neg (.k 2)) (.k 1))) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9af86b1224r82:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp9af86b1224r83:FQ.R:=.le (.neg (.v 0)) (.v 3)
private noncomputable def lp9af86b1224r84:FQ.R:=.le (.v 4) (.k 8)
private noncomputable def lp9af86b1224r85:FQ.R:=.le (.v 7) (.k 0)
private noncomputable def lp9af86b1224r86:FQ.R:=.le (.add (.add (.v 6) (.v 0)) (.v 2)) (.k 1)
private noncomputable def lp9af86b1224r87:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp9af86b1224r88:FQ.R:=.le (.add (.k 0) (.k 1)) (.v 7)
private noncomputable def lp9af86b1224r89:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp9af86b1224r90:FQ.R:=.le (.k 4) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp9af86b1224r91:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp9af86b1224r92:FQ.R:=.le (.k 0) (.v 7)
private noncomputable def lp9af86b1224r93:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp9af86b1224r94:FQ.R:=.le (.v 2) (.add (.v 3) (.v 7))
private noncomputable def lp9af86b1224r95:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp9af86b1224r96:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp9af86b1224r97:FQ.R:=.le (.k 32) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9af86b1224r98:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 13)
private noncomputable def lp9af86b1224r99:FQ.R:=.le (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)) (.sub (.add (.k 34) (.mul (31) (.v 0))) (.k 1))
private noncomputable def lp9af86b1224r100:FQ.R:=.le (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (18) (.v 10))) (.mul (10) (.v 5))) (.v 9)
private noncomputable def lp9af86b1224r101:FQ.R:=.le (.v 14) (.add (.add (.mul (2) (.v 4)) (.v 0)) (.k 1))
private noncomputable def lp9af86b1224r102:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp9af86b1224r103:FQ.R:=.le (.v 3) (.sub (.v 14) (.mul (2) (.v 7)))
private noncomputable def lp9af86b1224r104:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.k 3) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r105:FQ.R:=.le (.v 6) (.v 4)
private noncomputable def lp9af86b1224r106:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.v 14) (.k 3)) (.mul (4) (.v 7))))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r107:FQ.R:=.le (.add (.v 4) (.mul (2) (.v 7))) (.mul (2) (.v 14))
private noncomputable def lp9af86b1224r108:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r109:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (10) (.add (.sub (.sub (.mul (7) (.v 14)) (.mul (12) (.v 7))) (.mul (4) (.v 4))) (.k 3)))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r110:FQ.R:=.le (.sub (.sub (.sub (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (42) (.v 0))) (.k 16)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.sub (.mul (3) (.v 14)) (.mul (5) (.v 7))) (.mul (2) (.v 4))) (.k 1)))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r111:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 14)) (.v 6)) (.v 9)
private noncomputable def lp9af86b1224r112:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 14)
private noncomputable def lp9af86b1224r113:FQ.R:=.le (.sub (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6))) (.mul (40) (.v 4))) (.mul (10) (.v 14))) (.k 2)) (.mul (3) (.add (.add (.v 9) (.k 34)) (.mul (31) (.v 0))))
private noncomputable def lp9af86b1224r114:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.mul (3) (.sub (.k 1) (.v 6))) (.v 2)) (.mul (2) (.v 0)))))
private noncomputable def lp9af86b1224r115:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.sub (.add (.add (.mul (2) (.sub (.k 1) (.v 6))) (.v 4)) (.k 1)) (.mul (2) (.v 7)))))
private noncomputable def lp9af86b1224r116:FQ.R:=.le (.k 0) (.add (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14))) (.mul (20) (.add (.sub (.add (.sub (.mul (3) (.v 4)) (.mul (2) (.v 14))) (.mul (2) (.sub (.k 1) (.v 6)))) (.v 6)) (.k 1))))
private noncomputable def lp9af86b1224r117:FQ.R:=.le (.k 0) (.add (.mul (6) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.add (.sub (.add (.add (.sub (.neg (.v 14)) (.mul (12) (.v 7))) (.mul (8) (.v 4))) (.mul (10) (.sub (.k 1) (.v 6)))) (.mul (3) (.v 6))) (.v 0)) (.k 8))))
private noncomputable def lp9af86b1224r118:FQ.R:=.le (.k 0) (.add (.mul (12) (.add (.add (.add (.sub (.sub (.mul (2) (.v 9)) (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 14)) (.v 6)))) (.mul (15) (.sub (.k 1) (.v 6)))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 14)))) (.mul (20) (.add (.sub (.add (.add (.sub (.mul (-4) (.v 14)) (.mul (20) (.v 7))) (.mul (16) (.v 4))) (.mul (19) (.sub (.k 1) (.v 6)))) (.mul (7) (.v 6))) (.k 16))))
private noncomputable def lp9af86b1224r119:FQ.R:=.le (.add (.sub (.v 14) (.mul (2) (.v 7))) (.k 1)) (.v 3)
private noncomputable def lp9af86b1224r120:FQ.R:=.le (.k 1) (.v 5)
private noncomputable def lp9af86b1224r121:FQ.R:=.le (.k 3) (.v 14)
private noncomputable def lp9af86b1224r122:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (30000003000) (.sub (.v 0) (.v 1))) (.mul (30000003000) (.v 1))) (.mul (-27785437411) (.v 2))) (.mul (7891783772) (.v 3))) (.mul (15095706379) (.sub (.v 4) (.v 5)))) (.mul (-22987474151) (.v 6))) (.mul (-2964433299) (.sub (.v 7) (.v 5)))) (.mul (4930306653) (.v 8))) (.mul (26580872922) (.v 6))) (.mul (407920485) (.v 9))) (.mul (2306089109) (.v 10))) (.mul (-10786444059) (.v 11))) (.mul (100) (.v 12))) (.mul (642318076) (.v 13))) (.mul (273905925) (.v 14))) (.k 0)
private noncomputable def lp9af86b1224r123:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lp9af86b1224r124:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp9af86b1224r125:FQ.R:=.le (.sub (.v 11) (.k 32)) (.v 8)
private noncomputable def lp9af86b1224r126:FQ.R:=.le (.k 32) (.v 11)
private noncomputable def lp9af86b1224r127:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp9af86b1224r128:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 14)
private noncomputable def lp9af86b1224r129:FQ.R:=.le (.sub (.add (.mul (2) (.v 11)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp9af86b1224r130:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp9af86b1224r131:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9af86b1224r132:FQ.R:=.le (.mul (-15) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r133:FQ.R:=.le (.sub (.mul (2) (.v 11)) (.v 0)) (.v 4)
private noncomputable def lp9af86b1224r134:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp9af86b1224r135:FQ.R:=.eq (.v 11) (.k 32)
private noncomputable def lp9af86b1224r136:FQ.R:=.le (.mul (2) (.k 32)) (.v 13)
private noncomputable def lp9af86b1224r137:FQ.R:=.le (.mul (6) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r138:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9af86b1224r139:FQ.R:=.le (.v 7) (.k 10)
private noncomputable def lp9af86b1224r140:FQ.R:=.le (.mul (3) (.v 7)) (.sub (.add (.mul (2) (.v 4)) (.mul (3) (.v 0))) (.mul (4) (.v 2)))
private noncomputable def lp9af86b1224r141:FQ.R:=.le (.add (.k 10) (.k 1)) (.v 7)
private noncomputable def lp9af86b1224r142:FQ.R:=.le (.sub (.sub (.mul (2) (.v 7)) (.v 4)) (.mul (6) (.v 0))) (.mul (4) (.v 3))
private noncomputable def lp9af86b1224r143:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp9af86b1224r144:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp9af86b1224r145:FQ.R:=.le (.mul (4) (.k 32)) (.v 13)
private noncomputable def lp9af86b1224r146:FQ.R:=.le (.mul (30) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r147:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lp9af86b1224r148:FQ.R:=.le (.mul (-3) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r149:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lp9af86b1224r150:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 11))
private noncomputable def lp9af86b1224r151:FQ.R:=.le (.mul (2) (.add (.k 11) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9af86b1224r152:FQ.R:=.le (.v 14) (.add (.k 1) (.sub (.v 14) (.v 15)))
private noncomputable def lp9af86b1224r153:FQ.R:=.le (.sub (.v 14) (.v 15)) (.mul (2) (.k 0))
private noncomputable def lp9af86b1224r154:FQ.R:=.le (.add (.k 8) (.k 1)) (.v 4)
private noncomputable def lp9af86b1224r155:FQ.R:=.le (.k 0) (.v 15)
private noncomputable def lp9af86b1224r156:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 15)
private noncomputable def lp9af86b1224r157:FQ.R:=.le (.add (.v 15) (.mul (2) (.v 11))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp9af86b1224r158:FQ.R:=.le (.v 6) (.sub (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (4) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 4)) (.v 7))
private noncomputable def lp9af86b1224r159:FQ.R:=.le (.v 7) (.v 4)
private noncomputable def lp9af86b1224r160:FQ.R:=.le (.add (.mul (2) (.v 11)) (.v 15)) (.add (.v 7) (.v 4))
private noncomputable def lp9af86b1224r161:FQ.R:=.le (.v 15) (.k 32)
private noncomputable def lp9af86b1224r162:FQ.R:=.le (.mul (-10) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r163:FQ.R:=.le (.sub (.mul (4) (.v 11)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 15)
private noncomputable def lp9af86b1224r164:FQ.R:=.le (.v 15) (.mul (2) (.k 32))
private noncomputable def lp9af86b1224r165:FQ.R:=.le (.mul (-2) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r166:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp9af86b1224r167:FQ.R:=.le (.v 15) (.mul (3) (.k 32))
private noncomputable def lp9af86b1224r168:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 7))
private noncomputable def lp9af86b1224r169:FQ.R:=.le (.sub (.v 15) (.k 32)) (.v 13)
private noncomputable def lp9af86b1224r170:FQ.R:=.le (.mul (2) (.k 32)) (.v 11)
private noncomputable def lp9af86b1224r171:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 15))) (.v 14)
private noncomputable def lp9af86b1224r172:FQ.R:=.eq (.v 8) (.v 11)
private noncomputable def lp9af86b1224r173:FQ.R:=.eq (.v 11) (.mul (3) (.k 32))
private noncomputable def lp9af86b1224r174:FQ.R:=.le (.mul (2) (.v 11)) (.mul (3) (.v 8))
private noncomputable def lp9af86b1224r175:FQ.R:=.le (.v 15) (.sub (.mul (4) (.v 11)) (.k 32))
private noncomputable def lp9af86b1224r176:FQ.R:=.le (.mul (4) (.v 11)) (.v 13)
private noncomputable def lp9af86b1224r177:FQ.R:=.le (.mul (4) (.v 11)) (.v 15)
private noncomputable def lp9af86b1224r178:FQ.R:=.le (.mul (4) (.k 32)) (.v 8)
private noncomputable def lp9af86b1224r179:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp9af86b1224r180:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 11)) (.v 15)) (.v 4))
private noncomputable def lp9af86b1224r181:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lp9af86b1224r182:FQ.R:=.le (.mul (0) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r183:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 15)) (.v 0))
private noncomputable def lp9af86b1224r184:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lp9af86b1224r185:FQ.R:=.le (.mul (-13) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r186:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 14))
private noncomputable def lp9af86b1224r187:FQ.R:=.le (.add (.k 28) (.k 1)) (.v 4)
private noncomputable def lp9af86b1224r188:FQ.R:=.le (.mul (2) (.add (.k 14) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9af86b1224r189:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lp9af86b1224r190:FQ.R:=.le (.k 3) (.v 15)
private noncomputable def lp9af86b1224r191:FQ.R:=.le (.add (.add (.sub (.sub (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.k 34)) (.mul (31) (.v 0))) (.v 15)) (.v 6)) (.v 9)
private noncomputable def lp9af86b1224r192:FQ.R:=.eq (.v 15) (.k 1)
private noncomputable def lp9af86b1224r193:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 11)))) (.add (.mul (3) (.sub (.v 15) (.v 0))) (.v 6))
private noncomputable def lp9af86b1224r194:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp9af86b1224r195:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lp9af86b1224r196:FQ.R:=.le (.mul (-12) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r197:FQ.R:=.le (.sub (.add (.add (.sub (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (4) (.v 10))) (.mul (10) (.v 5))) (.mul (48) (.v 0))) (.k 28)) (.v 9)
private noncomputable def lp9af86b1224r198:FQ.R:=.le (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15))
private noncomputable def lp9af86b1224r199:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lp9af86b1224r200:FQ.R:=.le (.add (.k 53) (.k 1)) (.v 9)
private noncomputable def lp9af86b1224r201:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 15))
private noncomputable def lp9af86b1224r202:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r203:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp9af86b1224r204:FQ.R:=.le (.v 9) (.k 79)
private noncomputable def lp9af86b1224r205:FQ.R:=.le (.add (.k 79) (.k 1)) (.v 9)
private noncomputable def lp9af86b1224r206:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp9af86b1224r207:FQ.R:=.le (.sub (.sub (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (15) (.v 6))) (.mul (42) (.v 0))) (.k 31)) (.mul (15) (.v 15))) (.mul (20) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0))))) (.mul (2) (.v 9))
private noncomputable def lp9af86b1224r208:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 15)) (.k 0)
private noncomputable def lp9af86b1224r209:FQ.R:=.le (.sub (.sub (.add (.mul (5) (.add (.add (.sub (.mul (8) (.v 3)) (.mul (4) (.v 7))) (.v 15)) (.v 6))) (.mul (35) (.v 6))) (.k 25)) (.mul (21) (.v 0))) (.v 9)
private noncomputable def lp9af86b1224r210:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9af86b1224r211:FQ.R:=.le (.mul (-9) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r212:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp9af86b1224r213:FQ.R:=.eq (.v 11) (.mul (2) (.k 32))
private noncomputable def lp9af86b1224r214:FQ.R:=.le (.mul (-6) (.k 32)) (.v 14)
private noncomputable def lp9af86b1224r215:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lp9af86b1224r216:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lp9af86b1224r217:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 15) (.mul (2) (.v 11))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp9af86b1224r218:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lp9af86b1224r219:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lp9af86b1224r220:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 13)
private noncomputable def lp9af86b1224r221:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 16))) (.v 14)
@[reducible] private noncomputable def lp9af86b1224c0:List FQ.C:=[⟨[lp9af86b1224r0,lp9af86b1224r1],[1,1]⟩,⟨[lp9af86b1224r1,lp9af86b1224r0],[1,1]⟩,⟨[lp9af86b1224r2,lp9af86b1224r3],[1,1]⟩]
private theorem lp9af86b1224k0:FQ.allOk 1 lp9af86b1224c0=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c1:List FQ.C:=[⟨[lp9af86b1224r4,lp9af86b1224r5],[1,1]⟩]
private theorem lp9af86b1224k1:FQ.allOk 3 lp9af86b1224c1=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c2:List FQ.C:=[⟨[lp9af86b1224r6,lp9af86b1224r7,lp9af86b1224r8,lp9af86b1224r9,lp9af86b1224r10],[4,4,4,1,4]⟩,⟨[lp9af86b1224r11,lp9af86b1224r12,lp9af86b1224r13,lp9af86b1224r14,lp9af86b1224r15,lp9af86b1224r16,lp9af86b1224r17],[10,12,-6,1,-6,2,10]⟩,⟨[lp9af86b1224r11,lp9af86b1224r18,lp9af86b1224r19,lp9af86b1224r20,lp9af86b1224r21,lp9af86b1224r22,lp9af86b1224r23],[19,6,8,2,3,3,12]⟩,⟨[lp9af86b1224r11,lp9af86b1224r18,lp9af86b1224r24,lp9af86b1224r25,lp9af86b1224r26,lp9af86b1224r27],[2,1,1,1,-3,1]⟩]
private theorem lp9af86b1224k2:FQ.allOk 6 lp9af86b1224c2=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c3:List FQ.C:=[⟨[lp9af86b1224r6,lp9af86b1224r28,lp9af86b1224r29,lp9af86b1224r30,lp9af86b1224r31,lp9af86b1224r32,lp9af86b1224r33,lp9af86b1224r34,lp9af86b1224r35],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9af86b1224r6,lp9af86b1224r28,lp9af86b1224r29,lp9af86b1224r30,lp9af86b1224r31,lp9af86b1224r32,lp9af86b1224r33,lp9af86b1224r34,lp9af86b1224r36],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp9af86b1224r6,lp9af86b1224r28,lp9af86b1224r29,lp9af86b1224r30,lp9af86b1224r31,lp9af86b1224r32,lp9af86b1224r34,lp9af86b1224r37,lp9af86b1224r38],[14,6,6,2,2,12,-6,1,10]⟩]
private theorem lp9af86b1224k3:FQ.allOk 8 lp9af86b1224c3=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c4:List FQ.C:=[⟨[lp9af86b1224r11,lp9af86b1224r18,lp9af86b1224r39,lp9af86b1224r30,lp9af86b1224r40,lp9af86b1224r41,lp9af86b1224r42,lp9af86b1224r43,lp9af86b1224r44,lp9af86b1224r45],[10,14,6,6,2,2,12,-6,1,10]⟩,⟨[lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r29,lp9af86b1224r46,lp9af86b1224r32,lp9af86b1224r47,lp9af86b1224r48,lp9af86b1224r49,lp9af86b1224r50,lp9af86b1224r51],[14,6,2,2,12,6,-6,1,16,6]⟩,⟨[lp9af86b1224r11,lp9af86b1224r18,lp9af86b1224r39,lp9af86b1224r52,lp9af86b1224r53,lp9af86b1224r54,lp9af86b1224r55,lp9af86b1224r56,lp9af86b1224r57,lp9af86b1224r58],[20,42,42,25,50,-10,15,1,5,2]⟩]
private theorem lp9af86b1224k4:FQ.allOk 9 lp9af86b1224c4=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c5:List FQ.C:=[⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r65,lp9af86b1224r66,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r69,lp9af86b1224r70,lp9af86b1224r71],[2,9860613306,20098028967,16000,16000,200,815840970,4612178218,6073035269,18189542891,6073019269,21712386142,-15783535544,1284636152,547811850]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r75,lp9af86b1224r76,lp9af86b1224r77,lp9af86b1224r78,lp9af86b1224r79],[4,19721226612,2569272304,91949896604,28050051396,400,1631681940,6674244418,2550112018,43424868284,48525092320,1095623700,111141749644,3043845679]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r77,lp9af86b1224r80,lp9af86b1224r78,lp9af86b1224r81,lp9af86b1224r22,lp9af86b1224r82],[6,29581839918,3853908456,43424772284,114862715574,21712434142,21712434142,600,2447522910,1643435550,94500072622,79862887898,19059249637,72787638480,13836534654]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r83,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r77,lp9af86b1224r80,lp9af86b1224r78,lp9af86b1224r81,lp9af86b1224r22,lp9af86b1224r84],[4,19721226612,2569272304,76575143716,43424868284,400,1631681940,9224356436,1095623700,91949896604,111141749644,9087427401,48525092320,43424804284]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r83,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r77,lp9af86b1224r80,lp9af86b1224r78,lp9af86b1224r81,lp9af86b1224r22,lp9af86b1224r85],[1,4930306653,642318076,29999987000,16000,100,407920485,2306089109,273905925,22987474151,27785437411,4985907118,12131273080,10856201071]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r29,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r86,lp9af86b1224r87,lp9af86b1224r77,lp9af86b1224r22,lp9af86b1224r88],[4,19721226612,2569272304,74024967698,90683100470,45974980302,45974980302,400,1631681940,9224356436,17924928906,3043845679,1095623700,48525092320,94500072622]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r87,lp9af86b1224r77,lp9af86b1224r89,lp9af86b1224r90,lp9af86b1224r22,lp9af86b1224r91,lp9af86b1224r92],[4,19721226612,2569272304,120000012000,400,1631681940,9224356436,3043845679,1095623700,111141749644,45974980302,48525092320,91949896604,94500072622]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r93,lp9af86b1224r87,lp9af86b1224r77,lp9af86b1224r89,lp9af86b1224r22,lp9af86b1224r91,lp9af86b1224r94],[4,19721226612,2569272304,76575143716,400,1631681940,9224356436,43424868284,3043845679,1095623700,-24233079244,48525092320,91949896604,48525092320]⟩]
private theorem lp9af86b1224k5:FQ.allOk 14 lp9af86b1224c5=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c6:List FQ.C:=[⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r96,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r100],[18,88745519754,11561725368,91530604782,477819756364,55406604789,16326324619,1800,5036479621,97651012175,391327802706,23792916362,4930306650,4795879074,2306089109]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r29,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r86,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r102,lp9af86b1224r103],[4,19721226612,2569272304,874764444560,831310045360,400,310312876044,1631681940,24262546160,942451795004,130200118343,1095623700,24262546160,15038189724,334575422204]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r74,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r102,lp9af86b1224r104],[42,207072879426,26977359192,105261094762,708574444458,157942965022,4200,81204653381,254756734680,1023444709710,73907888744,11504048850,4458648469,157900992102,8566330185]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r64,lp9af86b1224r105,lp9af86b1224r74,lp9af86b1224r86,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r106],[106,522612505218,68085716056,10600,625399089237,42841182449,798172772519,201604263105,69155788532,441353210135,996697078382,210412838384,29034028050,23194481913,21619785705]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r74,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r102,lp9af86b1224r107,lp9af86b1224r108],[84,414145758852,53954718384,1338757717268,84715664911,8400,197138550846,312374918514,1523992311382,147815777488,23008097700,8917296938,3427065690,261448554019,17132660370]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r64,lp9af86b1224r105,lp9af86b1224r74,lp9af86b1224r86,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r109],[106,522612505218,68085716056,10600,1685992350237,126464881874,241361310494,117980563680,1141986664082,524976909560,376657941182,251204886884,29034028050,43590506163,21619785705]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r105,lp9af86b1224r74,lp9af86b1224r86,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r99,lp9af86b1224r102,lp9af86b1224r110],[106,522612505218,68085716056,10600,1482032107737,402489902069,254633926155,844204710032,388323547085,662202280682,226729657784,29034028050,31352891613,10188480601,21619785705]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r96,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r111,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r100],[18,88745519754,11561725368,91530604782,477819756364,55406604789,16326324619,1800,240600547,4795879074,97651012175,391327802706,23792916362,4930306650,2306089109]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r112,lp9af86b1224r86,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r113,lp9af86b1224r100],[54,266236559262,34685176104,401628890867,1624169449851,86789382420,5400,110138530950,151912981467,127745240100,1303520538714,92968270852,14790919950,5036479621,6918267327]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r64,lp9af86b1224r65,lp9af86b1224r86,lp9af86b1224r67,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r113,lp9af86b1224r103],[4,19721226612,2569272304,10296949980,48242978280,400,67900097384,9224356436,15891453520,46725203804,32208272920,22484737043,1095623700,543893980,76058507084]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r74,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r104],[2,9860613306,1284636152,2252317365,8917296938,28646041962,7945726760,200,4079204850,12131273080,46187663242,3094790086,547811850,7519094862,407920485]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r64,lp9af86b1224r65,lp9af86b1224r66,lp9af86b1224r86,lp9af86b1224r67,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r106],[4,19721226612,2569272304,20207922169,400,24475229100,9224356436,22344050663,26181041657,12237550550,22344050663,27108048884,6189580172,1095623700,815840970]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r29,lp9af86b1224r96,lp9af86b1224r62,lp9af86b1224r105,lp9af86b1224r74,lp9af86b1224r66,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r107,lp9af86b1224r108],[2,9860613306,1284636152,12329350562,64000,200,1068000247,7672656611,8917232938,33950112692,3094790086,547811850,3060478393,6118775275,407920485]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r74,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r114],[2,9860613306,1284636152,20608739190,8917296938,28646041962,7945726760,200,4079204850,12131273080,46187663242,3094790086,547811850,7519094862,407920485]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r74,lp9af86b1224r66,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r115],[2,9860613306,1284636152,5050807028,4170812862,12237646550,200,4079204850,10198028125,3866489910,29870843842,3094790086,547811850,5585849907,407920485]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r74,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r109,lp9af86b1224r116],[22,108466746366,14130997672,24775491015,110327880868,111146219082,177145501060,2200,133444003880,361212921062,34042690946,6025930350,82710043482,1223761455,3263363880]⟩]
private theorem lp9af86b1224k6:FQ.allOk 15 lp9af86b1224c6=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c7:List FQ.C:=[⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r74,lp9af86b1224r66,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r117],[4,19721226612,2569272304,12821083956,8341625724,27194763000,400,5438939800,21755791200,5013509920,59741687684,6189580172,1095623700,12531434764,135973495]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r101,lp9af86b1224r74,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r118],[8,39442453224,5138544608,850859760,35669187752,38439010648,64416545840,800,5438939800,48525092320,130361254968,12379160344,2191247400,30076379448,135973495]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r40,lp9af86b1224r62,lp9af86b1224r74,lp9af86b1224r68,lp9af86b1224r97,lp9af86b1224r98,lp9af86b1224r102,lp9af86b1224r110,lp9af86b1224r116],[4,19721226612,2569272304,5728396185,17834593876,24658445124,32208272920,400,24262546160,67900097384,6189580172,1095623700,15038189724,244752291,571088679]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r87,lp9af86b1224r77,lp9af86b1224r78,lp9af86b1224r22,lp9af86b1224r119,lp9af86b1224r107],[3,14790919959,1926954228,68962422453,57431357787,10856217071,10856217071,300,1223761455,6918267327,14095393337,821717775,39931443949,36393819240,94500072622,47250036311]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r62,lp9af86b1224r64,lp9af86b1224r87,lp9af86b1224r77,lp9af86b1224r78,lp9af86b1224r22,lp9af86b1224r119,lp9af86b1224r107,lp9af86b1224r109],[6,29581839918,3853908456,131806037631,38989505364,29870843842,29870843842,600,13836534654,36349196374,1643435550,47229249098,72787638480,254267422844,78183253222,1223761455]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r62,lp9af86b1224r64,lp9af86b1224r87,lp9af86b1224r77,lp9af86b1224r78,lp9af86b1224r22,lp9af86b1224r119,lp9af86b1224r107,lp9af86b1224r110],[12,59163679836,7707816912,263612075262,53503781628,67900097384,67900097384,1200,27673069308,74737995173,3286871100,61824859396,145575276960,500376435988,164524916144,2447522910]⟩,⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r75,lp9af86b1224r77,lp9af86b1224r80,lp9af86b1224r78,lp9af86b1224r81,lp9af86b1224r120,lp9af86b1224r121,lp9af86b1224r100],[36,177491039508,23123450736,460005911826,412445600364,3600,10072959242,667554507636,9860613300,344482266520,1000275746796,58725955519,276950458936,23060891090,4612178218]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r124,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r127,lp9af86b1224r87,lp9af86b1224r128,lp9af86b1224r129],[3,1926954228,20961517789,10856217071,10856217071,300,1223761455,3296981525,3621285802,29151247636,14790919959,76931660404,10780196313,14095393337,821717775,47250036311]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r130,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r87,lp9af86b1224r128,lp9af86b1224r82,lp9af86b1224r78,lp9af86b1224r129],[3,1926954228,10780196313,10181321476,10856217071,10856217071,300,1223761455,36393819240,14790919959,76931660404,14095393337,821717775,6918267327,39931443949,47250036311]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r124,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r127,lp9af86b1224r131,lp9af86b1224r132,lp9af86b1224r133],[6,3853908456,41923035578,21712434142,21712434142,600,2447522910,6593963050,7242571604,58302495272,29581839918,153863320808,21560392626,981458587,1643435550,94500072622]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r124,lp9af86b1224r127,lp9af86b1224r134,lp9af86b1224r135,lp9af86b1224r136,lp9af86b1224r137,lp9af86b1224r138,lp9af86b1224r139],[1,4930306653,6314546373,50266345549,100,407920485,2306089109,7519094862,20266342549,-7891783772,10786444059,642318076,273905925,22987490151,10856217071]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r29,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r130,lp9af86b1224r74,lp9af86b1224r127,lp9af86b1224r134,lp9af86b1224r140,lp9af86b1224r135,lp9af86b1224r136,lp9af86b1224r137,lp9af86b1224r138,lp9af86b1224r141],[5,24651533265,107139041399,500,2039602425,37595474310,11530445545,19742660766,-39458918860,56580891922,53932220295,3211590380,1369529625,1775666911,115461590411]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r142,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r143,lp9af86b1224r134,lp9af86b1224r144,lp9af86b1224r135,lp9af86b1224r145,lp9af86b1224r146],[30,147909199590,107801963130,392344481670,18174809433,72212551844,72212551844,3000,12237614550,69182673270,181969096200,-19629171740,272356457477,323593321770,19269542280,8217177750]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r135,lp9af86b1224r147,lp9af86b1224r148,lp9af86b1224r149,lp9af86b1224r78,lp9af86b1224r22,lp9af86b1224r150],[6,29581839918,3853908456,114862715574,21712434142,21712434142,600,2447522910,13836534654,64718664354,-981458587,1643435550,116060465248,79862887898,72787638480,21560392626]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r135,lp9af86b1224r147,lp9af86b1224r148,lp9af86b1224r78,lp9af86b1224r22,lp9af86b1224r151],[6,29581839918,3853908456,116060465248,114862715574,21712434142,21712434142,600,2447522910,13836534654,64718664354,-981458587,1643435550,79862887898,72787638480,94500072622]⟩]
private theorem lp9af86b1224k7:FQ.allOk 15 lp9af86b1224c7=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c8:List FQ.C:=[⟨[lp9af86b1224r59,lp9af86b1224r60,lp9af86b1224r72,lp9af86b1224r73,lp9af86b1224r6,lp9af86b1224r62,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r152,lp9af86b1224r77,lp9af86b1224r78,lp9af86b1224r81,lp9af86b1224r22,lp9af86b1224r103,lp9af86b1224r153,lp9af86b1224r154],[4,19721226612,2569272304,91949896604,120000012000,400,1631681940,9224356436,43424868284,1095623700,111141749644,30799861543,48525092320,43424868284,43424868284,135374828888]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r128,lp9af86b1224r133,lp9af86b1224r157],[10,6423180760,35933987710,84762403952,44781516782,61599723086,61599723086,1000,4079204850,9587748339,13473142751,31455481766,49303066530,154789536616,2739059250,30438456790,76236998548]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r87,lp9af86b1224r128,lp9af86b1224r102,lp9af86b1224r157],[20,12846361520,71867975420,193875573336,174790712576,135374828888,135374828888,2000,8158409700,99998581798,14209432668,98606133060,260877542368,15219228395,5478118500,53876799618,189000145244]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r156,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r128,lp9af86b1224r82,lp9af86b1224r133,lp9af86b1224r157],[15,9634771140,53900981565,127143605928,13473142751,53699132422,92399584629,92399584629,1500,6118807275,60656365400,73954599795,232184304924,4108588875,34591336635,45657685185,114355497822]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r156,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r87,lp9af86b1224r128,lp9af86b1224r82,lp9af86b1224r157],[60,38539084560,215603926260,581626720008,199997163596,324374974132,406124486664,406124486664,6000,24475229100,242625461600,295818399180,782632627104,45657685185,16434355500,138365346540,567000435732]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r65,lp9af86b1224r156,lp9af86b1224r125,lp9af86b1224r126,lp9af86b1224r127,lp9af86b1224r158,lp9af86b1224r159,lp9af86b1224r132,lp9af86b1224r160],[1,642318076,3576003273,18179722840,3945891886,100,407920485,2306089109,11984474369,8038582483,4930306653,10221027560,3963287384,3945891886,3111232010,273905925,8038582483]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r124,lp9af86b1224r126,lp9af86b1224r127,lp9af86b1224r134,lp9af86b1224r71,lp9af86b1224r161,lp9af86b1224r162,lp9af86b1224r163],[6,29581839918,41923035578,21712434142,21712434142,600,2447522910,6593963050,7242571604,58302495272,124281480890,21560392626,-3925834348,3853908456,47250036311,1643435550,47250036311]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r124,lp9af86b1224r126,lp9af86b1224r127,lp9af86b1224r134,lp9af86b1224r164,lp9af86b1224r136,lp9af86b1224r165,lp9af86b1224r163],[6,29581839918,41923035578,21712434142,21712434142,600,2447522910,6593963050,7242571604,58302495272,124281480890,21560392626,-3925834348,47250036311,3853908456,1643435550,47250036311]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r73,lp9af86b1224r166,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r130,lp9af86b1224r74,lp9af86b1224r126,lp9af86b1224r134,lp9af86b1224r167,lp9af86b1224r136,lp9af86b1224r137,lp9af86b1224r163,lp9af86b1224r168],[3,14790919959,39332569112,39931443949,10856217071,10856217071,300,1223761455,22557284586,6918267327,162366271295,-1962917174,48681400868,1926954228,821717775,48681400868,50112765425]⟩,⟨[lp9af86b1224r122,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r143,lp9af86b1224r127,lp9af86b1224r134,lp9af86b1224r144,lp9af86b1224r169,lp9af86b1224r170,lp9af86b1224r171,lp9af86b1224r163,lp9af86b1224r172],[3,4812833334,33130724940,10856217071,10856217071,300,1223761455,6918267327,18196909620,5967362979,-1962917174,16982040485,1926954228,6573760194,821717775,6035543103,-14790919959]⟩,⟨[lp9af86b1224r122,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r74,lp9af86b1224r124,lp9af86b1224r127,lp9af86b1224r134,lp9af86b1224r140,lp9af86b1224r169,lp9af86b1224r171,lp9af86b1224r163,lp9af86b1224r173,lp9af86b1224r174,lp9af86b1224r175],[6,41923035578,600,2447522910,6593963050,7242571604,58302495272,21560392626,-47350702632,21712434142,3853908456,1643435550,47250036311,-3286907082,9860613306,35178950105]⟩,⟨[lp9af86b1224r122,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r142,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r143,lp9af86b1224r134,lp9af86b1224r144,lp9af86b1224r171,lp9af86b1224r173,lp9af86b1224r174,lp9af86b1224r176,lp9af86b1224r177],[30,107801963130,392344481670,18174809433,72212551844,72212551844,3000,12237614550,69182673270,181969096200,-19629171740,272356457477,8217177750,-16434535410,49303066530,19269542280,41085888750]⟩,⟨[lp9af86b1224r122,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r75,lp9af86b1224r143,lp9af86b1224r125,lp9af86b1224r134,lp9af86b1224r144,lp9af86b1224r169,lp9af86b1224r171,lp9af86b1224r163,lp9af86b1224r178],[6,21560392626,76032430251,16466319692,16466319692,600,2447522910,13836534654,15738343350,14688112911,16434319530,1320280102,50423672849,3853908456,1643435550,12071086206,13147520388]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r126,lp9af86b1224r127,lp9af86b1224r179,lp9af86b1224r180,lp9af86b1224r181,lp9af86b1224r71,lp9af86b1224r182],[6,29581839918,147857528488,45724674851,67186803542,67186803542,600,2447522910,13836534654,24262546160,75255777668,21560392626,66435887189,-69987221011,21755726113,3853908456,1643435550]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r18,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r126,lp9af86b1224r183,lp9af86b1224r180,lp9af86b1224r184,lp9af86b1224r185,lp9af86b1224r186,lp9af86b1224r187],[4,19721226612,2569272304,13099355800,5784366372,53450328100,400,1631681940,9224356436,10025459816,30355471496,26725164050,-36750623866,5470798253,1095623700,41098759134,42847767772]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r127,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r184,lp9af86b1224r185,lp9af86b1224r188],[6,29581839918,3853908456,46223037166,144598304392,26725164050,26725164050,600,2447522910,13836534654,15038189724,44773778542,-15038189724,34642284906,1524906367,1643435550,69436423082]⟩]
private theorem lp9af86b1224k8:FQ.allOk 16 lp9af86b1224c8=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c9:List FQ.C:=[⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r126,lp9af86b1224r180,lp9af86b1224r189,lp9af86b1224r71,lp9af86b1224r165],[15,73954599795,53900981565,145406680002,49999290899,81093743533,101531121666,101531121666,1500,6118807275,34591336635,60656365400,121703556981,-141750108933,21171371688,9634771140,4108588875]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r130,lp9af86b1224r126,lp9af86b1224r180,lp9af86b1224r147,lp9af86b1224r148,lp9af86b1224r78,lp9af86b1224r82,lp9af86b1224r190],[5,24651533265,3211590380,17966993855,48468893334,33843707222,33843707222,500,2039602425,60656365400,40567852327,-47250036311,7057123896,1369529625,3552358167,11530445545,47250036311]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r64,lp9af86b1224r191,lp9af86b1224r127,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r147,lp9af86b1224r148,lp9af86b1224r89,lp9af86b1224r192,lp9af86b1224r22,lp9af86b1224r151],[1,4930306653,642318076,63357904143,100,2306089109,407920485,46003436178,15751262891,42288969841,-2788786913,273905925,-18217998767,15343342406,12131273080,42002116922]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r156,lp9af86b1224r193,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r135,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r82,lp9af86b1224r78,lp9af86b1224r197],[3,14790919959,50190847334,40812959372,300,8052068230,33291843746,97942270283,8052068230,95076497759,-18156452379,1926954228,821717775,2023221507,43095971083,1223761455]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r155,lp9af86b1224r70,lp9af86b1224r74,lp9af86b1224r126,lp9af86b1224r193,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r102,lp9af86b1224r198,lp9af86b1224r199,lp9af86b1224r200],[4,19721226612,76575143716,400,24262546160,21247238790,11641568987,-8913369539,19601170607,-7891783772,2569272304,1095623700,15038189724,32737067216,91489298503,1631681940]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r70,lp9af86b1224r74,lp9af86b1224r127,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r102,lp9af86b1224r201,lp9af86b1224r202,lp9af86b1224r203,lp9af86b1224r78,lp9af86b1224r204],[62,305679012486,6200,376069465480,60436157742,1479659600476,3628078732610,-579569396976,39823720712,16982167350,233091940722,1022412851966,45724674851,860058285906,1662260961740,66158279632]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r74,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r102,lp9af86b1224r201,lp9af86b1224r203,lp9af86b1224r78,lp9af86b1224r205],[2,9860613306,31449343702,60000006000,200,12131273080,10856217071,43285322260,-3945891886,1284636152,547811850,7519094862,10856217071,35118763231,55570874822,815840970]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r64,lp9af86b1224r127,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r202,lp9af86b1224r203,lp9af86b1224r89,lp9af86b1224r192,lp9af86b1224r22],[2,9860613306,134058377016,200,4612178218,91191031386,38029253542,97631395202,-8025096736,1284636152,547811850,407920485,84004233844,-35620156564,33950048692,24262546160]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r6,lp9af86b1224r70,lp9af86b1224r74,lp9af86b1224r193,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r102,lp9af86b1224r206,lp9af86b1224r207,lp9af86b1224r78,lp9af86b1224r203],[18,88745519754,173683638038,1800,109181457720,150800604276,415688969178,422331514314,-72225870624,11561725368,4930306650,67671853758,46713982798,3671284365,620277543496,71511540840]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r29,lp9af86b1224r70,lp9af86b1224r74,lp9af86b1224r127,lp9af86b1224r193,lp9af86b1224r180,lp9af86b1224r135,lp9af86b1224r195,lp9af86b1224r71,lp9af86b1224r196,lp9af86b1224r102,lp9af86b1224r208,lp9af86b1224r209],[3,14790919959,49395917236,530609940,300,18196909620,83886922173,49395980206,130150543203,95076497759,-18156452379,1926954228,821717775,11278642293,24156204690,1223761455]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r70,lp9af86b1224r64,lp9af86b1224r191,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r127,lp9af86b1224r193,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r135,lp9af86b1224r210,lp9af86b1224r211],[6,29581839918,3853908456,44130489482,600,640463619,2447522910,13196071035,15465165470,3398412116,23520986062,57545315626,36962261720,85725351358,16732721478,1643435550]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r70,lp9af86b1224r64,lp9af86b1224r191,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r127,lp9af86b1224r193,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r135,lp9af86b1224r132,lp9af86b1224r212],[6,29581839918,3853908456,44130489482,600,640463619,2447522910,13196071035,15465165470,3398412116,23520986062,57545315626,36962261720,85725351358,1643435550,16732721478]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r183,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r213,lp9af86b1224r172,lp9af86b1224r214],[1,642318076,6773241668,10277735181,9323492143,7125734783,766048989,100,407920485,2306089109,2506364954,3179842897,-5686207851,4704749264,-5516278296,-4930306653,273905925]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r74,lp9af86b1224r156,lp9af86b1224r183,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r173,lp9af86b1224r174,lp9af86b1224r214],[1,642318076,6773241668,10277735181,9323492143,7125734783,766048989,100,407920485,2306089109,2506364954,3179842897,-5686207851,4704749264,-3872842745,1643435551,273905925]⟩,⟨[lp9af86b1224r122,lp9af86b1224r123,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r180,lp9af86b1224r194,lp9af86b1224r215,lp9af86b1224r178,lp9af86b1224r214],[3,1926954228,10780196313,40372734234,32582654647,4927350473,11837675658,11837675658,300,1223761455,6918267327,12131273080,-17058623553,14114247792,1757914929,14790919959,821717775]⟩]
private theorem lp9af86b1224k9:FQ.allOk 16 lp9af86b1224c9=true:=by decide +kernel
@[reducible] private noncomputable def lp9af86b1224c10:List FQ.C:=[⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r126,lp9af86b1224r134,lp9af86b1224r71,lp9af86b1224r216,lp9af86b1224r162,lp9af86b1224r217],[60,295818399180,215603926260,581626720008,199997163596,324374974132,406124486664,406124486664,6000,24475229100,138365346540,242625461600,486814227924,338741947008,38539084560,141750108933,16434355500,141750108933]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r126,lp9af86b1224r134,lp9af86b1224r218,lp9af86b1224r136,lp9af86b1224r165,lp9af86b1224r217],[60,295818399180,215603926260,581626720008,199997163596,324374974132,406124486664,406124486664,6000,24475229100,138365346540,242625461600,486814227924,338741947008,141750108933,38539084560,16434355500,141750108933]⟩,⟨[lp9af86b1224r122,lp9af86b1224r60,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r29,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r126,lp9af86b1224r134,lp9af86b1224r219,lp9af86b1224r136,lp9af86b1224r137,lp9af86b1224r217],[60,295818399180,215603926260,581626720008,199997163596,324374974132,406124486664,406124486664,6000,24475229100,138365346540,242625461600,486814227924,338741947008,141750108933,38539084560,16434355500,141750108933]⟩,⟨[lp9af86b1224r122,lp9af86b1224r95,lp9af86b1224r6,lp9af86b1224r40,lp9af86b1224r155,lp9af86b1224r18,lp9af86b1224r61,lp9af86b1224r70,lp9af86b1224r63,lp9af86b1224r64,lp9af86b1224r156,lp9af86b1224r75,lp9af86b1224r125,lp9af86b1224r140,lp9af86b1224r220,lp9af86b1224r170,lp9af86b1224r221,lp9af86b1224r217],[30,107801963130,332891853750,61352038216,128887778014,105208579539,105208579539,3000,12237614550,69182673270,112533946106,26336354082,147909199590,75048714517,19269542280,307159326060,8217177750,60355431030]⟩]
private theorem lp9af86b1224k10:FQ.allOk 17 lp9af86b1224c10=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF3263x74:Rules53 .f 32 ⟨30000003000,30000003000,-27785437411,7891783772,15095706379,-22987474151,-2964433299,0,4930306653,26580872922,407920485,2306089109,-10786444059,100,642318076,0,273905925⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 0 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 un ue ezr erz t0 l0 y0
  ·rcases h.noGPay with d0x0|⟨d0x0,d0x1⟩|d0x0
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 0 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.pos ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.cz h.limit h.pay.pos ut ez t0 y0 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz h.limit ut erz t0 y0 d0x0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 3 ζ h.q.hc h.q.hL h.cz h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 4 ζ h.q.hc h.q.hL h.q.hv.1 h.q.hr h.cz ut ezr erz t0 y0 d0x0 d1x0 d1x2 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 5 ζ h.q.hc h.q.hL h.cz h.limit h.pay.pole.1 re ut ez ezr erz t0 y0 d0x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 6 ζ h.q.hc h.q.hL h.cz h.limit re ut ez ezr erz t0 y0 d0x0 d1x0 d1x3
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 7 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.q.ha h.cz h.pay.pos h.pay.floor ezr erz t0 y0 d0x1
   ·rcases h.zeros60 with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 8 ζ h.q.hc h.q.hL h.q.he.1 h.q.hv.1 h.q.hr h.cz av ez ezr erz t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 9 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.limit h.pay.pole.1 un ez ezr t0 y0 d0x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 10 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 11 ζ h.q.hc h.q.hL h.q.hi h.cz h.limit h.pay.pole.1 un ue ez ezr erz t0 y0 d1x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 12 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.cz re ut ue erz t0 y0 d1x0 d1x2 d1x3
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp9af86b1224k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp9af86b1224k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
    ·rcases h.zero67 with d2x0|d2x0|d2x0|⟨d2x0,d2x1⟩|d2x0|d2x0|d2x0
     ·exact False.elim (FQ.f1 lp9af86b1224k0 0 d1x0 d2x0)
     ·exact False.elim (FQ.f3 lp9af86b1224k1 0 d1x1 d2x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 13 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k6 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz t0 y0 d1x0 d2x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 2 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz ut erz t0 y0 d1x0 d1x3 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 0 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut ue erz t0 y0 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.cz h.limit ut erz t0 y0 d1x0 d2x0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases splitGap53 h.q.hp (by decide) (3) with d0x0|d0x0
   ·exact False.elim (FQ.f6 lp9af86b1224k2 0 h.q.hv.1 ez kwz tf d0x0)
   ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
    ·rcases splitMultiple53 hb0 (by decide) (-2) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 1 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uk kwz y0 d1x0 d2x0
     ·rcases h.uCases with d3x0|⟨d3x0,d3x1,d3x2,d3x3,d3x4⟩
      ·rcases h.zeros60 with ⟨d4x0,d4x1⟩|⟨d4x0,d4x1⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩|⟨d4x0,d4x1,d4x2,d4x3⟩
       ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos y0 d0x0 d1x0 d2x0 d3x0 d4x0
       ·rcases splitGap53 (show (a-a%2)%2=0 by omega) (by decide) (0) with d5x0|d5x0
        ·rcases step53 r (8) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 3 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 0 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos h.pay.pole.1 ay y0 d1x0 d2x0 d3x0 d4x1 d5x0 d6x0
        ·rcases step53 w (0) with d6x0|d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 4 ζ h.q.hc h.q.hL h.q.hi h.q.hK h.cz h.pay.pos h.pay.pole.1 y0 d0x0 d1x0 d2x0 d3x0 d6x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hv.1 h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ez tf y0 d3x0 d6x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 3 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d3x0 d4x1 d4x2
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 4 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 tf y0 d1x0 d3x0 d4x1 d4x2 d4x3
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 tf y0 d1x0 d3x0 d4x1 d4x2 d4x3
      ·rcases h.fix with d4x0|⟨d4x0,d4x1,d4x2⟩
       ·exact False.elim (FQ.f1 lp9af86b1224k0 1 d3x1 d4x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.cz h.pay.pos uk y0 d0x0 d1x0 d2x0 d3x0 d3x2 d4x2
    ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d1x0
     rcases h.neg hz with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 6 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 tf y0 d1x0 d1x3 d1x5 ve d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f14 lp9af86b1224k5 7 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pos h.pay.pole.1 kz tf y0 d1x0 d1x5 ve d2x1
 ·intro k r e w a H G c b v i p T u z L xT yT h lev hb0 hg ie hw hf hp cost
  norm_num[Level53] at lev
  subst H
  obtain ⟨re,un,um,ut,uv,av,uk,ur,ue,yn,ya,ay,cm,rb⟩:=h.basics
  simp only[Line53.price,Line53.val,zero_mul,mul_zero,add_zero,zero_add]
  obtain ⟨ef,gr,her,lf⟩:=h.outside hg hw hf
  obtain ⟨cost,more⟩:=cost
  rcases cost with ⟨z0x0,z0x1⟩|⟨z0x0,z0x1⟩
  ·rcases h.fix with d0x0|⟨d0x0,d0x1,d0x2⟩
   ·rcases hf with d1x0|d1x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 1 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut av cm hg z0x1 d1x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d2x0
    ·rcases more (by omega) with d2x0|d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 2 ζ h.q.hL h.q.he.1 h.q.hi h.q.ha h.b0 h.so h.cz h.pay.pos ut av cm hg z0x0 z0x1 d0x0 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 7 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d2x0
   ·rcases h.cash67 with d1x0|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9af86b1224k0 1 d0x0 d1x0)
    ·rcases hf with d2x0|d2x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 3 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x1 d0x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 8 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
     ·rcases more (by omega) with d3x0|d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 4 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos av cm hg z0x0 z0x1 d0x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 8 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um cm hg z0x0 z0x1 d0x0 d0x1 d3x0
  ·rcases hf with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 9 ζ h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv cm hg ie z0x0 z0x1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 5 ζ h.q.hL h.q.he.1 h.q.hi h.b0 h.cz h.pay.pos h.pay.pole.1 un av cm hg ie ef hw z0x1 d0x0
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9af86b1224k10 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 6 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9af86b1224k10 1 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 7 ζ h.q.hc h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ut uv hg ie hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9af86b1224k10 2 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 8 ζ h.q.hc h.q.he.2 h.q.hv.2 h.b0 h.so h.cz h.pay.pos um ut hg hk wax0 wax1 wax3 d0x0 d1x0
     ·rcases step53 w (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 10 ζ h.q.hc h.q.he.1 h.q.hi h.cz h.pay.pos ut uv ie hk g0x0 wax1 wax3 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 11 ζ h.q.hc h.q.hv.1 h.cz h.pay.pos um ut ie hk hs g0x0 wax1 wax3 d1x0 d2x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 12 ζ h.q.hc h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp9af86b1224k10 3 ζ h.q.he.1 h.q.hi h.q.hr h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av uk cm hs lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp9af86b1224k0 2 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 9 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur ie hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 10 ζ h.q.hi h.cz h.pay.pos h.pay.pole.1 ut uv ie hk hs lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 11 ζ h.q.he.1 h.q.hi h.q.hs h.b0 h.so h.cz h.pay.pos h.pay.pole.1 ur hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 12 ζ h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut uk ur cm hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lp9af86b1224k3 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp9af86b1224k3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 13 ζ h.q.hc h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg ie hw high.eq wax0 wax1 wax2
   ·rcases splitGap53 h.q.hp (by decide) (14) with d0x0|d0x0
    ·rcases step53 r (28) with d1x0|d1x0
     ·exact False.elim (FQ.f8 lp9af86b1224k3 2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 14 ζ h.q.hc h.q.hL h.q.hi h.q.hv.1 h.b0 h.cz h.pay.pos ut av hg la high.eq wax0 wax1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k8 15 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos ut av ie high.eq g0x0 wax0 wax1 d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 0 ζ h.q.hc h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av hg high.eq wax0 wax1 wax3
   ·rcases step53 r (22) with d0x0|d0x0
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·exact False.elim (FQ.f9 lp9af86b1224k4 0 h.q.he.2 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg high.eq wax0 d1x0)
     ·exact False.elim (FQ.f9 lp9af86b1224k4 1 h.q.hv.1 h.q.ha h.b0 h.so hg ie high.eq wax0 d0x0 d1x0)
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.uCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4⟩
      ·rcases splitGap53 h.q.hp (by decide) (11) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 13 ζ h.q.hc h.q.hL h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d0x0 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp9af86b1224k7 14 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos h.pay.pole.1 g0x0 wax0 wax2 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.b0 h.so h.cz h.pay.pos um hg high.eq wax0 wax2 d1x0 d2x1 d2x2
     ·rcases splitGap53 h.q.hp (by decide) (11) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp9af86b1224k2 1 h.q.he.2 hg high.eq wax0 d1x1 d1x3 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 2 ζ h.q.hc h.q.hL h.q.hi h.cz h.pay.pole.1 h.pay.floor ie high.eq g0x0 wax0 wax2 d1x0 d1x1 d1x5 d2x0
   ·rcases h.mains60 high with ⟨d0x0,d0x1⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases h.cash67 with d2x0|⟨d2x0,d2x1⟩
      ·exact False.elim (FQ.f1 lp9af86b1224k0 1 d0x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 3 ζ h.q.hc h.q.he.1 h.q.hi h.cz av lm high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x1
     ·exact False.elim (FQ.f1 lp9af86b1224k0 1 d0x0 d1x4)
    ·rcases splitGap53 h.q.hp (by decide) (10) with d1x0|d1x0
     ·rcases step53 p (53) with d2x0|d2x0
      ·exact False.elim (FQ.f9 lp9af86b1224k4 2 h.q.he.2 h.q.hv.1 h.q.hv.2 high.eq g0x0 wax0 d0x1 d0x3 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 4 ζ h.q.hc h.q.ha h.cz ut hg lm high.eq high.w2 wax0 wax1 wax2 d0x0 d0x2 d1x0 d2x0
     ·rcases h.vCases with d2x0|⟨d2x0,d2x1,d2x2,d2x3,d2x4,d2x5⟩
      ·rcases step53 p (79) with d3x0|d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 5 ζ h.q.hc h.cz ut ie high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0 d3x0
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 6 ζ h.q.hc h.q.he.1 h.q.hi h.cz ut high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d1x0 d2x0 d3x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 7 ζ h.q.hc h.q.hi h.cz h.pay.pole.1 ie high.eq g0x0 wax0 wax1 wax2 d0x3 d1x0 d2x0 d2x1 d2x5
    ·rcases h.vCases with d1x0|⟨d1x0,d1x1,d1x2,d1x3,d1x4,d1x5⟩
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp9af86b1224k2 2 h.q.he.2 h.q.ha hg lm d0x1 d1x0 d2x0)
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 8 ζ h.q.hc h.q.hi h.cz ut lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3 d1x0 d2x0
     ·exact False.elim (FQ.f6 lp9af86b1224k2 3 h.q.he.2 h.q.hi high.w2 d0x2 d1x0 d1x1)
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 9 ζ h.q.hc h.q.he.1 h.q.hv.1 h.cz ut ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x3
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 10 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 11 ζ h.q.hc h.q.hL h.q.he.1 h.cz h.pay.pole.1 h.pay.floor ut av ie lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 12 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 13 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.b0 h.so h.cz h.pay.pos ut av la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp9af86b1224k9 14 ζ h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pos h.pay.pole.1 av high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF3263x74

section ProofsLocalPay72PriceProofF3263x34
set_option linter.all false
set_option Elab.async false
namespace ProximityPrize.SubmissionBinaryLower
section
set_option maxHeartbeats 40000000
set_option maxRecDepth 8000
private noncomputable def lp14fe384025r0:FQ.R:=.le (.mul (2) (.k 32)) (.v 0)
private noncomputable def lp14fe384025r1:FQ.R:=.eq (.v 0) (.k 32)
private noncomputable def lp14fe384025r2:FQ.R:=.le (.k 2) (.v 0)
private noncomputable def lp14fe384025r3:FQ.R:=.le (.v 0) (.k 0)
private noncomputable def lp14fe384025r4:FQ.R:=.le (.v 0) (.k 1)
private noncomputable def lp14fe384025r5:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 1)
private noncomputable def lp14fe384025r6:FQ.R:=.le (.sub (.v 1) (.v 0)) (.mul (2) (.k 10))
private noncomputable def lp14fe384025r7:FQ.R:=.le (.k 0) (.v 0)
private noncomputable def lp14fe384025r8:FQ.R:=.le (.add (.add (.v 1) (.v 2)) (.v 0)) (.k 1)
private noncomputable def lp14fe384025r9:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 4)) (.v 2))
private noncomputable def lp14fe384025r10:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 5)) (.v 4))) (.neg (.k 32))
private noncomputable def lp14fe384025r11:FQ.R:=.le (.sub (.v 5) (.v 1)) (.mul (2) (.k 3))
private noncomputable def lp14fe384025r12:FQ.R:=.le (.k 0) (.v 1)
private noncomputable def lp14fe384025r13:FQ.R:=.le (.k 32) (.v 2)
private noncomputable def lp14fe384025r14:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 3)) (.mul (2) (.v 2)))) (.add (.mul (3) (.sub (.v 1) (.v 4))) (.v 0))
private noncomputable def lp14fe384025r15:FQ.R:=.le (.v 5) (.k 0)
private noncomputable def lp14fe384025r16:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 0)) (.v 5)) (.mul (2) (.v 4)))
private noncomputable def lp14fe384025r17:FQ.R:=.le (.v 3) (.k 21)
private noncomputable def lp14fe384025r18:FQ.R:=.le (.add (.v 1) (.v 0)) (.k 1)
private noncomputable def lp14fe384025r19:FQ.R:=.le (.k 0) (.v 2)
private noncomputable def lp14fe384025r20:FQ.R:=.le (.k 0) (.v 3)
private noncomputable def lp14fe384025r21:FQ.R:=.le (.add (.sub (.mul (4) (.v 0)) (.mul (3) (.v 1))) (.v 3)) (.sub (.mul (2) (.v 4)) (.v 5))
private noncomputable def lp14fe384025r22:FQ.R:=.le (.k 32) (.v 6)
private noncomputable def lp14fe384025r23:FQ.R:=.le (.add (.v 7) (.k 1)) (.v 5)
private noncomputable def lp14fe384025r24:FQ.R:=.eq (.v 5) (.sub (.add (.mul (2) (.v 6)) (.v 2)) (.v 7))
private noncomputable def lp14fe384025r25:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (0) (.k 32))
private noncomputable def lp14fe384025r26:FQ.R:=.eq (.mul (4) (.add (.sub (.v 4) (.v 7)) (.v 5))) (.mul (1) (.k 32))
private noncomputable def lp14fe384025r27:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5364728585) (.sub (.v 0) (.v 1))) (.mul (4681786279) (.v 1))) (.mul (-4504698101) (.v 2))) (.mul (1631768072) (.v 3))) (.mul (2054794349) (.sub (.v 4) (.v 5)))) (.mul (-1247173705) (.v 6))) (.mul (-681693506) (.sub (.v 7) (.v 5)))) (.mul (81080829) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (638515140) (.v 11))) (.mul (6000) (.v 10))) (.mul (100) (.v 12))) (.mul (88682448) (.v 13))) (.mul (35473063) (.v 14))) (.k 0)
private noncomputable def lp14fe384025r28:FQ.R:=.le (.k 0) (.v 11)
private noncomputable def lp14fe384025r29:FQ.R:=.le (.k 0) (.v 4)
private noncomputable def lp14fe384025r30:FQ.R:=.le (.add (.sub (.mul (4) (.v 2)) (.mul (3) (.v 0))) (.v 1)) (.sub (.mul (2) (.v 3)) (.v 7))
private noncomputable def lp14fe384025r31:FQ.R:=.le (.k 0) (.v 12)
private noncomputable def lp14fe384025r32:FQ.R:=.le (.k 0) (.v 5)
private noncomputable def lp14fe384025r33:FQ.R:=.le (.mul (2) (.v 5)) (.v 10)
private noncomputable def lp14fe384025r34:FQ.R:=.le (.add (.v 6) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp14fe384025r35:FQ.R:=.le (.k 0) (.sub (.v 8) (.v 9))
private noncomputable def lp14fe384025r36:FQ.R:=.le (.add (.add (.v 6) (.mul (2) (.v 2))) (.mul (2) (.v 5))) (.v 4)
private noncomputable def lp14fe384025r37:FQ.R:=.le (.k 0) (.add (.add (.v 3) (.v 7)) (.v 0))
private noncomputable def lp14fe384025r38:FQ.R:=.le (.k 0) (.v 13)
private noncomputable def lp14fe384025r39:FQ.R:=.le (.k 0) (.v 14)
private noncomputable def lp14fe384025r40:FQ.R:=.le (.neg (.k 32)) (.v 13)
private noncomputable def lp14fe384025r41:FQ.R:=.le (.k 0) (.v 6)
private noncomputable def lp14fe384025r42:FQ.R:=.le (.v 1) (.v 0)
private noncomputable def lp14fe384025r43:FQ.R:=.le (.mul (2) (.v 5)) (.add (.v 4) (.v 0))
private noncomputable def lp14fe384025r44:FQ.R:=.le (.add (.v 6) (.mul (2) (.v 2))) (.add (.sub (.v 4) (.v 7)) (.v 0))
private noncomputable def lp14fe384025r45:FQ.R:=.le (.k 32) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp14fe384025r46:FQ.R:=.le (.mul (-9) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp14fe384025r47:FQ.R:=.le (.v 6) (.k 1)
private noncomputable def lp14fe384025r48:FQ.R:=.le (.v 5) (.add (.v 3) (.v 0))
private noncomputable def lp14fe384025r49:FQ.R:=.le (.mul (2) (.v 2)) (.add (.v 3) (.v 0))
private noncomputable def lp14fe384025r50:FQ.R:=.le (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.v 14)
private noncomputable def lp14fe384025r51:FQ.R:=.le (.v 2) (.k 0)
private noncomputable def lp14fe384025r52:FQ.R:=.le (.mul (2) (.add (.k 3) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp14fe384025r53:FQ.R:=.le (.k 0) (.v 10)
private noncomputable def lp14fe384025r54:FQ.R:=.le (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.neg (.k 32))
private noncomputable def lp14fe384025r55:FQ.R:=.eq (.v 2) (.k 1)
private noncomputable def lp14fe384025r56:FQ.R:=.eq (.v 6) (.k 0)
private noncomputable def lp14fe384025r57:FQ.R:=.lt (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul (5364728585) (.sub (.v 0) (.v 1))) (.mul (4681786279) (.v 1))) (.mul (-4504698101) (.v 2))) (.mul (1631768072) (.v 3))) (.mul (2054794349) (.sub (.v 4) (.v 5)))) (.mul (-1247173705) (.v 6))) (.mul (-681693506) (.sub (.v 7) (.v 5)))) (.mul (81080829) (.sub (.add (.sub (.v 8) (.v 9)) (.mul (2) (.v 10))) (.mul (2) (.v 5))))) (.mul (638515140) (.v 11))) (.mul (5000) (.v 6))) (.mul (6000) (.v 10))) (.mul (-1418915692) (.v 12))) (.mul (100) (.v 13))) (.mul (88682448) (.v 14))) (.mul (35473063) (.v 15))) (.k 0)
private noncomputable def lp14fe384025r58:FQ.R:=.le (.neg (.k 32)) (.v 14)
private noncomputable def lp14fe384025r59:FQ.R:=.le (.add (.v 2) (.mul (3) (.v 5))) (.v 8)
private noncomputable def lp14fe384025r60:FQ.R:=.le (.sub (.v 12) (.k 32)) (.v 11)
private noncomputable def lp14fe384025r61:FQ.R:=.le (.k 32) (.v 12)
private noncomputable def lp14fe384025r62:FQ.R:=.le (.sub (.mul (11) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))) (.mul (15) (.k 32))) (.v 15)
private noncomputable def lp14fe384025r63:FQ.R:=.le (.sub (.mul (2) (.v 12)) (.v 0)) (.v 4)
private noncomputable def lp14fe384025r64:FQ.R:=.le (.add (.v 8) (.mul (2) (.v 12))) (.add (.v 3) (.mul (2) (.v 7)))
private noncomputable def lp14fe384025r65:FQ.R:=.le (.add (.v 0) (.v 2)) (.k 1)
private noncomputable def lp14fe384025r66:FQ.R:=.le (.add (.v 2) (.v 5)) (.k 1)
private noncomputable def lp14fe384025r67:FQ.R:=.le (.sub (.add (.mul (2) (.v 12)) (.v 4)) (.v 0)) (.add (.mul (2) (.v 3)) (.mul (2) (.v 7)))
private noncomputable def lp14fe384025r68:FQ.R:=.le (.k 0) (.v 8)
private noncomputable def lp14fe384025r69:FQ.R:=.le (.add (.v 0) (.v 2)) (.v 6)
private noncomputable def lp14fe384025r70:FQ.R:=.le (.v 12) (.v 4)
private noncomputable def lp14fe384025r71:FQ.R:=.le (.add (.k 32) (.v 6)) (.v 4)
private noncomputable def lp14fe384025r72:FQ.R:=.le (.k 0) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp14fe384025r73:FQ.R:=.le (.mul (-15) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r74:FQ.R:=.le (.v 5) (.k 1)
private noncomputable def lp14fe384025r75:FQ.R:=.le (.v 8) (.add (.k 1) (.sub (.v 8) (.v 9)))
private noncomputable def lp14fe384025r76:FQ.R:=.eq (.v 3) (.sub (.v 4) (.v 7))
private noncomputable def lp14fe384025r77:FQ.R:=.eq (.v 12) (.k 32)
private noncomputable def lp14fe384025r78:FQ.R:=.le (.mul (2) (.k 32)) (.v 14)
private noncomputable def lp14fe384025r79:FQ.R:=.le (.mul (6) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r80:FQ.R:=.le (.mul (2) (.add (.k 7) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp14fe384025r81:FQ.R:=.le (.mul (2) (.v 2)) (.v 4)
private noncomputable def lp14fe384025r82:FQ.R:=.le (.mul (4) (.k 32)) (.v 14)
private noncomputable def lp14fe384025r83:FQ.R:=.le (.mul (30) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r84:FQ.R:=.le (.add (.v 6) (.v 1)) (.add (.add (.sub (.sub (.add (.sub (.mul (2) (.v 3)) (.v 7)) (.mul (3) (.v 0))) (.mul (4) (.v 2))) (.v 1)) (.v 8)) (.v 0))
private noncomputable def lp14fe384025r85:FQ.R:=.le (.add (.v 4) (.k 1)) (.v 7)
private noncomputable def lp14fe384025r86:FQ.R:=.eq (.v 7) (.sub (.add (.mul (2) (.v 12)) (.v 8)) (.v 4))
private noncomputable def lp14fe384025r87:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (2) (.k 32))
private noncomputable def lp14fe384025r88:FQ.R:=.le (.mul (0) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r89:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (3) (.k 32))
private noncomputable def lp14fe384025r90:FQ.R:=.le (.mul (-13) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r91:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (4) (.k 32))
private noncomputable def lp14fe384025r92:FQ.R:=.le (.mul (-2) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r93:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (5) (.k 32))
private noncomputable def lp14fe384025r94:FQ.R:=.le (.mul (-3) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r95:FQ.R:=.le (.v 4) (.k 22)
private noncomputable def lp14fe384025r96:FQ.R:=.le (.add (.k 22) (.k 1)) (.v 4)
private noncomputable def lp14fe384025r97:FQ.R:=.le (.k 2) (.v 10)
private noncomputable def lp14fe384025r98:FQ.R:=.le (.k 3) (.v 8)
private noncomputable def lp14fe384025r99:FQ.R:=.ge (.mul (2) (.sub (.mul (3) (.v 4)) (.mul (2) (.v 12)))) (.add (.mul (3) (.sub (.v 8) (.v 0))) (.v 6))
private noncomputable def lp14fe384025r100:FQ.R:=.le (.mul (5) (.v 7)) (.add (.add (.sub (.add (.mul (4) (.v 12)) (.mul (4) (.v 4))) (.mul (2) (.v 6))) (.mul (5) (.v 0))) (.k 2))
private noncomputable def lp14fe384025r101:FQ.R:=.eq (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7))) (.mul (6) (.k 32))
private noncomputable def lp14fe384025r102:FQ.R:=.le (.mul (-12) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r103:FQ.R:=.le (.sub (.v 10) (.mul (2) (.v 5))) (.mul (4) (.k 0))
private noncomputable def lp14fe384025r104:FQ.R:=.le (.v 7) (.sub (.add (.mul (2) (.v 4)) (.v 0)) (.mul (4) (.v 2)))
private noncomputable def lp14fe384025r105:FQ.R:=.le (.mul (4) (.add (.k 0) (.k 1))) (.sub (.v 10) (.mul (2) (.v 5)))
private noncomputable def lp14fe384025r106:FQ.R:=.le (.v 4) (.k 21)
private noncomputable def lp14fe384025r107:FQ.R:=.le (.add (.k 21) (.k 1)) (.v 4)
private noncomputable def lp14fe384025r108:FQ.R:=.le (.v 10) (.k 0)
private noncomputable def lp14fe384025r109:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 10))
private noncomputable def lp14fe384025r110:FQ.R:=.le (.k 0) (.sub (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.v 6)) (.v 8))
private noncomputable def lp14fe384025r111:FQ.R:=.le (.mul (2) (.add (.k 10) (.k 1))) (.sub (.v 4) (.v 6))
private noncomputable def lp14fe384025r112:FQ.R:=.le (.k 2) (.sub (.add (.mul (3) (.v 6)) (.v 2)) (.mul (2) (.v 0)))
private noncomputable def lp14fe384025r113:FQ.R:=.le (.sub (.add (.add (.sub (.mul (2) (.v 4)) (.v 7)) (.k 1)) (.v 6)) (.v 8)) (.k 0)
private noncomputable def lp14fe384025r114:FQ.R:=.eq (.v 8) (.k 1)
private noncomputable def lp14fe384025r115:FQ.R:=.le (.mul (7) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp14fe384025r116:FQ.R:=.le (.mul (-9) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r117:FQ.R:=.le (.mul (8) (.k 32)) (.mul (4) (.add (.sub (.v 3) (.v 4)) (.v 7)))
private noncomputable def lp14fe384025r118:FQ.R:=.eq (.v 12) (.mul (2) (.k 32))
private noncomputable def lp14fe384025r119:FQ.R:=.eq (.v 11) (.v 12)
private noncomputable def lp14fe384025r120:FQ.R:=.le (.mul (-6) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r121:FQ.R:=.eq (.v 12) (.mul (3) (.k 32))
private noncomputable def lp14fe384025r122:FQ.R:=.le (.mul (2) (.v 12)) (.mul (3) (.v 11))
private noncomputable def lp14fe384025r123:FQ.R:=.le (.mul (4) (.k 32)) (.v 12)
private noncomputable def lp14fe384025r124:FQ.R:=.le (.mul (4) (.k 32)) (.v 11)
private noncomputable def lp14fe384025r125:FQ.R:=.le (.v 16) (.k 32)
private noncomputable def lp14fe384025r126:FQ.R:=.le (.mul (-10) (.k 32)) (.v 15)
private noncomputable def lp14fe384025r127:FQ.R:=.le (.mul (4) (.sub (.sub (.add (.v 8) (.mul (2) (.v 12))) (.v 7)) (.v 4))) (.v 16)
private noncomputable def lp14fe384025r128:FQ.R:=.le (.sub (.mul (4) (.v 12)) (.mul (2) (.add (.v 4) (.v 0)))) (.v 16)
private noncomputable def lp14fe384025r129:FQ.R:=.le (.v 16) (.mul (2) (.k 32))
private noncomputable def lp14fe384025r130:FQ.R:=.le (.v 16) (.mul (3) (.k 32))
private noncomputable def lp14fe384025r131:FQ.R:=.le (.sub (.v 4) (.v 6)) (.mul (2) (.k 7))
private noncomputable def lp14fe384025r132:FQ.R:=.le (.sub (.v 16) (.k 32)) (.v 14)
private noncomputable def lp14fe384025r133:FQ.R:=.le (.mul (2) (.k 32)) (.v 12)
private noncomputable def lp14fe384025r134:FQ.R:=.le (.add (.mul (-6) (.k 32)) (.mul (5) (.v 16))) (.v 15)
private noncomputable def lp14fe384025r135:FQ.R:=.le (.v 16) (.sub (.mul (4) (.v 12)) (.k 32))
private noncomputable def lp14fe384025r136:FQ.R:=.le (.mul (4) (.v 12)) (.v 14)
private noncomputable def lp14fe384025r137:FQ.R:=.le (.mul (4) (.v 12)) (.v 16)
@[reducible] private noncomputable def lp14fe384025c0:List FQ.C:=[⟨[lp14fe384025r0,lp14fe384025r1],[1,1]⟩,⟨[lp14fe384025r2,lp14fe384025r3],[1,1]⟩]
private theorem lp14fe384025k0:FQ.allOk 1 lp14fe384025c0=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c1:List FQ.C:=[⟨[lp14fe384025r4,lp14fe384025r5,lp14fe384025r6],[1,1,1]⟩]
private theorem lp14fe384025k1:FQ.allOk 2 lp14fe384025c1=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c2:List FQ.C:=[⟨[lp14fe384025r7,lp14fe384025r8,lp14fe384025r9,lp14fe384025r10,lp14fe384025r11],[4,4,4,1,4]⟩,⟨[lp14fe384025r4,lp14fe384025r12,lp14fe384025r13,lp14fe384025r14,lp14fe384025r15,lp14fe384025r16,lp14fe384025r17],[7,6,8,2,3,3,12]⟩]
private theorem lp14fe384025k2:FQ.allOk 6 lp14fe384025c2=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c3:List FQ.C:=[⟨[lp14fe384025r7,lp14fe384025r18,lp14fe384025r19,lp14fe384025r20,lp14fe384025r21,lp14fe384025r22,lp14fe384025r23,lp14fe384025r24,lp14fe384025r25],[14,6,1,2,2,2,5,-1,1]⟩,⟨[lp14fe384025r7,lp14fe384025r18,lp14fe384025r19,lp14fe384025r20,lp14fe384025r21,lp14fe384025r22,lp14fe384025r23,lp14fe384025r24,lp14fe384025r26],[14,6,1,2,2,2,5,-1,1]⟩]
private theorem lp14fe384025k3:FQ.allOk 8 lp14fe384025c3=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c4:List FQ.C:=[⟨[lp14fe384025r27,lp14fe384025r28,lp14fe384025r7,lp14fe384025r29,lp14fe384025r12,lp14fe384025r30,lp14fe384025r31,lp14fe384025r32,lp14fe384025r33,lp14fe384025r34,lp14fe384025r35,lp14fe384025r36,lp14fe384025r37,lp14fe384025r38,lp14fe384025r39],[6,3831090840,14548045683,4845723864,529269320,4626923156,600,4477727111,973005948,3222794239,486484974,4260247991,536762120,532094688,212838378]⟩,⟨[lp14fe384025r27,lp14fe384025r28,lp14fe384025r40,lp14fe384025r41,lp14fe384025r7,lp14fe384025r19,lp14fe384025r29,lp14fe384025r42,lp14fe384025r31,lp14fe384025r33,lp14fe384025r43,lp14fe384025r35,lp14fe384025r44,lp14fe384025r45,lp14fe384025r46],[2,1277030280,177364896,2132575746,3525722217,244450110,1535274501,1365884612,200,324335316,1210927185,162161658,4626923156,177368902,70946126]⟩,⟨[lp14fe384025r27,lp14fe384025r28,lp14fe384025r40,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r31,lp14fe384025r33,lp14fe384025r48,lp14fe384025r35,lp14fe384025r49,lp14fe384025r37,lp14fe384025r50,lp14fe384025r51,lp14fe384025r52],[1,638515140,88682448,753194128,1489203435,682942306,100,162167658,1210927185,81080829,1102534393,879121266,35473063,2299629315,493979577]⟩,⟨[lp14fe384025r27,lp14fe384025r28,lp14fe384025r40,lp14fe384025r7,lp14fe384025r42,lp14fe384025r31,lp14fe384025r53,lp14fe384025r35,lp14fe384025r49,lp14fe384025r37,lp14fe384025r54,lp14fe384025r50,lp14fe384025r55,lp14fe384025r15,lp14fe384025r56],[4,2554060560,354729792,3980895432,2731769224,400,648670632,324323316,9253846312,5492403372,493979577,141892252,-488900220,6141050004,4988694820]⟩]
private theorem lp14fe384025k4:FQ.allOk 15 lp14fe384025c4=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c5:List FQ.C:=[⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r60,lp14fe384025r61,lp14fe384025r62,lp14fe384025r63,lp14fe384025r64],[5,443412240,6235843525,7835611774,4451512559,2091332892,5506044422,500,8797840203,810838290,4950825376,405404145,3192575700,10939443762,177365315,2469897885,4950825376]⟩,⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r65,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r66,lp14fe384025r35,lp14fe384025r60,lp14fe384025r61,lp14fe384025r54,lp14fe384025r62,lp14fe384025r67],[6,532094688,7483012230,6697006700,1254932872,529269320,4626923156,600,973005948,7265563110,486484974,3831090840,21048653116,3957351419,212838378,12865528214]⟩,⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r68,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r60,lp14fe384025r61,lp14fe384025r54,lp14fe384025r62,lp14fe384025r64],[20,1773648960,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,12770302800,35854101816,2469897885,709461260,25731056428]⟩,⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r66,lp14fe384025r35,lp14fe384025r60,lp14fe384025r69,lp14fe384025r70,lp14fe384025r71,lp14fe384025r72,lp14fe384025r73],[3,266047344,9503857357,264634660,2313461578,300,277410100,486502974,3910191655,243242487,1915545420,350056336,2341201656,4091562451,67095265,106419189]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r74,lp14fe384025r33,lp14fe384025r66,lp14fe384025r59,lp14fe384025r75,lp14fe384025r69,lp14fe384025r76,lp14fe384025r77,lp14fe384025r78,lp14fe384025r79,lp14fe384025r80],[3,1915545420,11845059013,264634660,2313461578,300,1577306582,486502974,1325747512,243242487,243242487,2691257992,-268381060,4256747076,266047344,106419189,6432764107]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r34,lp14fe384025r35,lp14fe384025r69,lp14fe384025r76,lp14fe384025r81,lp14fe384025r77,lp14fe384025r82,lp14fe384025r83],[3,1915545420,5412294906,264634660,2313461578,300,1230992553,486502974,4863774108,243242487,1122267993,-268381060,1568989999,4256747076,266047344,106419189]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r19,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r84,lp14fe384025r85,lp14fe384025r86,lp14fe384025r87,lp14fe384025r39,lp14fe384025r88],[2,1277030280,476572626,3413478436,3555777634,886132678,200,324335316,807284790,162161658,2812267764,2017764784,1259719656,-2825049574,636064695,177364896,70946126]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r84,lp14fe384025r86,lp14fe384025r89,lp14fe384025r90],[10,6385151400,886824480,3642582786,8818037592,6989634932,13999729202,3170943734,1000,1621676580,4036423950,810808290,11541899508,8829104264,-12865528214,1920603819,354730630]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r84,lp14fe384025r86,lp14fe384025r91,lp14fe384025r39,lp14fe384025r92],[10,6385151400,3642582786,8818037592,6989634932,13999729202,3170943734,1000,1621676580,4036423950,810808290,11541899508,8829104264,-12865528214,1920603819,886824480,354730630]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r58,lp14fe384025r19,lp14fe384025r68,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r53,lp14fe384025r35,lp14fe384025r61,lp14fe384025r84,lp14fe384025r86,lp14fe384025r93,lp14fe384025r94,lp14fe384025r15,lp14fe384025r95],[1,638515140,88682448,985381739,556929597,1936746359,125351255,100,162167658,81080829,2189280912,1247168705,-1804098302,278317962,35473063,1535262501,862575801]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r53,lp14fe384025r35,lp14fe384025r61,lp14fe384025r84,lp14fe384025r86,lp14fe384025r93,lp14fe384025r94,lp14fe384025r15,lp14fe384025r96],[8,5108121120,709459584,1456853658,7369144092,12066353736,488900220,800,1297341264,648646632,5689666428,8520495982,-8520495982,1241161957,283784504,12282100008,2953210982]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r74,lp14fe384025r75,lp14fe384025r61,lp14fe384025r86,lp14fe384025r93,lp14fe384025r94,lp14fe384025r97,lp14fe384025r98],[10,6385151400,886824480,12471687050,17647141856,2953210982,5170624938,12000047998,1000,15352625010,810808290,11541899508,-12865528214,1920603819,354730630,1621676580,13676336504]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r59,lp14fe384025r75,lp14fe384025r99,lp14fe384025r100,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r97,lp14fe384025r103],[60,38310908400,949112842,87025687302,40976538360,6000,59938644498,4864849740,18357931586,27761538936,122749370920,-24476521080,5320946880,2128383780,210343241562,53580151197,43850091717]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r19,lp14fe384025r68,lp14fe384025r42,lp14fe384025r38,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r99,lp14fe384025r104,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r105,lp14fe384025r106],[1,638515140,457727138,5152790606,1964682306,682942306,100,403642395,81080829,1738850576,789441567,2313461578,-407942018,88682448,35473063,162167658,5677010137]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r35,lp14fe384025r99,lp14fe384025r86,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r105,lp14fe384025r107,lp14fe384025r15],[3,1915545420,1428044537,7104974103,2048826918,300,243242487,2313461578,6940384734,8883670232,-1223826054,266047344,106419189,13514094303,486502974,4119302529,3632781555]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r74,lp14fe384025r75,lp14fe384025r99,lp14fe384025r100,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r105,lp14fe384025r98],[30,19155454200,474556421,43512843651,20488269180,3000,36327815550,2432424870,9178965793,13880769468,61374685460,-12238260540,2660473440,1064191890,135140943030,4865029740,29969322249]⟩]
private theorem lp14fe384025k5:FQ.allOk 16 lp14fe384025c5=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c6:List FQ.C:=[⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r68,lp14fe384025r42,lp14fe384025r38,lp14fe384025r33,lp14fe384025r35,lp14fe384025r61,lp14fe384025r99,lp14fe384025r86,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r108,lp14fe384025r109],[6,3831090840,18300731026,14209948206,4097653836,600,4605787503,486484974,1179257144,9363572558,13880769468,-2447652108,532094688,212838378,27028188606,3632781555,20181291354]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r41,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r33,lp14fe384025r35,lp14fe384025r86,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r108,lp14fe384025r110,lp14fe384025r111],[2,1277030280,251864276,9363572558,1365884612,200,1535262501,162161658,2313461578,7464754540,-815884036,177364896,70946126,9009396202,1210927185,2313461578,5059663264]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r33,lp14fe384025r75,lp14fe384025r99,lp14fe384025r86,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r108,lp14fe384025r112,lp14fe384025r111],[18,11493272520,56475948088,12292961508,1800,13817362509,1459454922,13394284494,41642308404,55247961288,-7342956324,1596284064,638515134,87277890092,10898344665,6193324274,27634725018]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r41,lp14fe384025r42,lp14fe384025r38,lp14fe384025r33,lp14fe384025r75,lp14fe384025r69,lp14fe384025r99,lp14fe384025r86,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r51,lp14fe384025r108,lp14fe384025r113],[6,3831090840,8607657446,4097653836,600,4605787503,486484974,3726716832,10605811502,23092344474,12274937092,-2447652108,532094688,212838378,23301471774,3632781555,9211575006]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r53,lp14fe384025r35,lp14fe384025r86,lp14fe384025r104,lp14fe384025r77,lp14fe384025r101,lp14fe384025r39,lp14fe384025r102,lp14fe384025r55,lp14fe384025r114,lp14fe384025r15],[3,1915545420,3741506115,8045334838,2048826918,300,486502974,243242487,940360735,6000023999,6137468546,-1223826054,266047344,106419189,-10486001693,940360735,4605787503]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r33,lp14fe384025r66,lp14fe384025r59,lp14fe384025r75,lp14fe384025r99,lp14fe384025r86,lp14fe384025r104,lp14fe384025r77,lp14fe384025r115,lp14fe384025r116],[15,9577727100,1330236720,10951020703,32470164318,10244134590,1500,2432514870,5351151879,4270918632,1216212435,7756509872,20214823419,14487100251,30687342730,6119130270,532095945]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r42,lp14fe384025r38,lp14fe384025r33,lp14fe384025r66,lp14fe384025r59,lp14fe384025r75,lp14fe384025r99,lp14fe384025r86,lp14fe384025r104,lp14fe384025r77,lp14fe384025r73,lp14fe384025r117],[15,9577727100,1330236720,10951020703,32470164318,10244134590,1500,2432514870,5351151879,4270918632,1216212435,7756509872,20214823419,14487100251,30687342730,532095945,6119130270]⟩,⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r99,lp14fe384025r84,lp14fe384025r86,lp14fe384025r104,lp14fe384025r118,lp14fe384025r119,lp14fe384025r120],[4,354729792,1782391658,5901217654,2876407317,918895747,400,648670632,1614569580,324323316,861642765,2344640397,-1374281682,837519562,-3073532216,-2554060560,141892252]⟩,⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r99,lp14fe384025r84,lp14fe384025r86,lp14fe384025r104,lp14fe384025r121,lp14fe384025r122,lp14fe384025r120],[4,354729792,1782391658,5901217654,2876407317,918895747,400,648670632,1614569580,324323316,861642765,2344640397,-1374281682,837519562,-2222178696,851353520,141892252]⟩,⟨[lp14fe384025r57,lp14fe384025r58,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r99,lp14fe384025r84,lp14fe384025r86,lp14fe384025r104,lp14fe384025r123,lp14fe384025r124,lp14fe384025r120],[4,354729792,1782391658,5901217654,2876407317,918895747,400,648670632,1614569580,324323316,861642765,2344640397,-1374281682,837519562,519471656,2554060560,141892252]⟩]
private theorem lp14fe384025k6:FQ.allOk 16 lp14fe384025c6=true:=by decide +kernel
@[reducible] private noncomputable def lp14fe384025c7:List FQ.C:=[⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r68,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r76,lp14fe384025r39,lp14fe384025r125,lp14fe384025r126,lp14fe384025r127],[20,12770302800,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,23083799016,15364830552,1773648960,6432764107,709461260,6432764107]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r66,lp14fe384025r35,lp14fe384025r61,lp14fe384025r76,lp14fe384025r39,lp14fe384025r125,lp14fe384025r126,lp14fe384025r128],[6,3831090840,7483012230,5442073828,529269320,4626923156,600,1254932872,973005948,8520495982,486484974,17217562276,-536762120,532094688,6432764107,212838378,6432764107]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r68,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r76,lp14fe384025r129,lp14fe384025r78,lp14fe384025r92,lp14fe384025r127],[20,12770302800,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,23083799016,15364830552,6432764107,1773648960,709461260,6432764107]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r66,lp14fe384025r35,lp14fe384025r61,lp14fe384025r76,lp14fe384025r129,lp14fe384025r78,lp14fe384025r92,lp14fe384025r128],[6,3831090840,7483012230,5442073828,529269320,4626923156,600,1254932872,973005948,8520495982,486484974,17217562276,-536762120,6432764107,532094688,212838378,6432764107]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r68,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r35,lp14fe384025r61,lp14fe384025r76,lp14fe384025r130,lp14fe384025r78,lp14fe384025r79,lp14fe384025r127],[20,12770302800,24943374100,35294283712,13979269864,17658208528,10341249876,24000095996,2000,3243353160,8072847900,1621616580,23083799016,15364830552,6432764107,1773648960,709461260,6432764107]⟩,⟨[lp14fe384025r57,lp14fe384025r28,lp14fe384025r47,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r66,lp14fe384025r59,lp14fe384025r75,lp14fe384025r61,lp14fe384025r69,lp14fe384025r76,lp14fe384025r130,lp14fe384025r78,lp14fe384025r79,lp14fe384025r128,lp14fe384025r131],[6,3831090840,17380891698,529269320,4626923156,600,973005948,5806108188,486484974,486484974,32557515572,2227902820,-536762120,10267752431,532094688,212838378,10267752431,7669976648]⟩,⟨[lp14fe384025r57,lp14fe384025r47,lp14fe384025r7,lp14fe384025r19,lp14fe384025r68,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r59,lp14fe384025r34,lp14fe384025r35,lp14fe384025r60,lp14fe384025r76,lp14fe384025r132,lp14fe384025r133,lp14fe384025r134,lp14fe384025r127],[3,2629697268,4849419018,836840453,2352248920,1328825712,3377652630,300,486502974,840324236,1111808847,243242487,1915545420,1860001044,266047344,4043944656,106419189,798143289]⟩,⟨[lp14fe384025r57,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r66,lp14fe384025r59,lp14fe384025r34,lp14fe384025r75,lp14fe384025r76,lp14fe384025r81,lp14fe384025r132,lp14fe384025r133,lp14fe384025r134,lp14fe384025r128,lp14fe384025r119],[3,888504899,4704513227,264634660,2313461578,300,486502974,50052878,243242487,2853001216,243242487,-268381060,1983476313,266047344,851371500,106419189,798143289,-1915545420]⟩,⟨[lp14fe384025r57,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r66,lp14fe384025r35,lp14fe384025r76,lp14fe384025r132,lp14fe384025r134,lp14fe384025r128,lp14fe384025r121,lp14fe384025r122,lp14fe384025r135],[6,7483012230,5442073828,529269320,4626923156,600,1254932872,973005948,8520495982,486484974,-536762120,532094688,212838378,6432764107,-425712720,1277030280,4836477529]⟩,⟨[lp14fe384025r57,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r32,lp14fe384025r33,lp14fe384025r34,lp14fe384025r35,lp14fe384025r69,lp14fe384025r76,lp14fe384025r81,lp14fe384025r134,lp14fe384025r121,lp14fe384025r122,lp14fe384025r136,lp14fe384025r137],[3,5412294906,264634660,2313461578,300,1230992553,486502974,4863774108,243242487,1122267993,-268381060,1568989999,106419189,-212856360,638515140,266047344,532095945]⟩,⟨[lp14fe384025r57,lp14fe384025r47,lp14fe384025r7,lp14fe384025r12,lp14fe384025r30,lp14fe384025r38,lp14fe384025r33,lp14fe384025r66,lp14fe384025r59,lp14fe384025r34,lp14fe384025r75,lp14fe384025r60,lp14fe384025r76,lp14fe384025r81,lp14fe384025r132,lp14fe384025r134,lp14fe384025r128,lp14fe384025r124],[3,888504899,4704513227,264634660,2313461578,300,486502974,50052878,243242487,2853001216,243242487,1064173920,-268381060,1983476313,266047344,106419189,798143289,851371500]⟩]
private theorem lp14fe384025k7:FQ.allOk 17 lp14fe384025c7=true:=by decide +kernel
end
end ProximityPrize.SubmissionBinaryLower
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option maxHeartbeats 49000000
set_option maxRecDepth 7200
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
theorem pay72PriceProofF3263x34:Rules53 .f 32 ⟨5364728585,4681786279,-4504698101,1631768072,2054794349,-1247173705,-681693506,81080829,638515140,5000,0,6000,-1418915692,100,88682448,0,35473063⟩:=by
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
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp14fe384025k4 0 ζ h.q.hc h.q.hi h.q.hr h.b0 h.so h.cz un ut ue yn ezr kwz l0 y0
  ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp14fe384025k4 1 ζ h.q.hc h.q.hL h.q.he.1 h.q.hi h.q.hv.1 h.q.hr h.bi h.cz ut ur yn erz t0 y0
  ·have tf:4*(k-r+w)≤ -32:=by omega
   rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
   ·rcases splitGap53 h.q.hp (by decide) (3) with d1x0|d1x0
    ·exact False.elim (FQ.f6 lp14fe384025k2 0 h.q.hv.1 ez kwz tf d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f15 lp14fe384025k4 2 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uk yn kz kwz y0 d0x0 d1x0
   ·obtain ⟨ve,vr,vw,_⟩:=hz.hv d0x0
    exact Int.not_lt.mp fun ζ=>FQ.f15 lp14fe384025k4 3 ζ h.q.hc h.q.hL h.q.hi h.bi h.cz h.pay.pole.1 yn kz kwz tf y0 d0x0 d0x5 ve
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 0 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz un ut av yn cm hg z0x1 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv yn cm hg z0x0 z0x1 d1x0
   ·rcases more (by omega) with d1x0|d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 2 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn cm hg z0x0 z0x1 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 1 ζ h.q.hL h.q.he.2 h.q.hi h.q.hv.2 h.b0 h.so h.cz ut uv yn cm hg z0x0 z0x1 d1x0
  ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 3 ζ h.q.hL h.q.hi h.b0 h.so h.cz un ut uv yn cm ie gr her z0x0 z0x1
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
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 0 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hk hL wax0 wax1 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 1 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hk hL wax0 wax1 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 2 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 3 ζ h.q.hc h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hg hk wax0 wax1 wax3 d0x0
   ·rcases nu with d0x0|d0x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 4 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av yn hg hk wax0 wax1 wax3 d0x0
    ·rcases splitGap53 h.q.hp (by decide) (7) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 5 ζ h.q.hc h.q.he.2 h.b0 h.so h.cz ut uv av ay hg ie hk wax0 wax1 wax3 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 4 ζ h.q.hc h.q.hi h.b0 h.so h.cz um ut uv av ay ie hk g0x0 wax1 wax3 d1x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 5 ζ h.q.hc h.q.hi h.b0 h.so h.cz un ut ue yn ie hk rv g0x0 wax0 wax2
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   rcases nu with d0x0|d0x0
   ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 6 ζ h.q.he.2 h.q.hi h.q.hv.1 h.q.ha h.b0 h.so h.cz ut av ue yn cm hk lmu g0x0 y d0x0
   ·rcases h.bucket hg with d1x0|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩|⟨d1x0,d1x1⟩
    ·exact False.elim (FQ.f1 lp14fe384025k0 0 g0x0 d1x0)
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 7 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv av ue ay hk rv lmu g0x0 y d0x0 d1x1
    ·rcases nearDiv53 nuq with d2x0|⟨d2x0,d2x1⟩
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 8 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz un ut uv yn hk lmu y d0x0 d1x0 d1x1 d2x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 9 ζ h.q.hi h.b0 h.so h.cz un ut ue yn ie hk rv y d1x0 d1x1 d2x0 d2x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f17 lp14fe384025k7 10 ζ h.q.he.2 h.q.hi h.b0 h.so h.cz ut uv av ue ay cm hk rv lmu y d0x0 d1x1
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
   ·exact False.elim (FQ.f8 lp14fe384025k3 0 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact False.elim (FQ.f8 lp14fe384025k3 1 h.q.hv.1 h.q.hv.2 h.q.ha h.b0 h.so hg hw high.eq wax0)
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 6 ζ h.q.hc h.q.he.2 h.q.hv.1 h.b0 h.so h.cz ut av yn hg la hw high.eq wax0 wax1 wax2
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 7 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av yn hg la high.eq wax0 wax1
   ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 8 ζ h.q.hc h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz ut av yn hg la high.eq wax0 wax1 wax3
   ·rcases h.uCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4⟩
    ·rcases step53 r (22) with d1x0|d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 9 ζ h.q.hc h.q.hL h.q.hv.1 h.q.ha h.b0 h.so h.cz h.pay.pole.1 yn hg la high.eq wax0 wax2 d0x0 d1x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 10 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz h.pay.pole.1 yn hg la high.eq wax0 wax2 d0x0 d1x0
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 11 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.q.hv.1 h.b0 h.so h.cz um ay hg high.eq wax0 wax2 d0x1 d0x2
   ·rcases h.vCases with d0x0|⟨d0x0,d0x1,d0x2,d0x3,d0x4,d0x5⟩
    ·rcases h.mains60 high with ⟨d1x0,d1x1⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩|⟨d1x0,d1x1,d1x2,d1x3,d1x4⟩
     ·rcases splitGap53 h.modT (by decide) (0) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 12 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz av ay lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·rcases h.cash67 with d3x0|⟨d3x0,d3x1⟩
       ·exact False.elim (FQ.f1 lp14fe384025k0 1 d1x0 d3x0)
       ·rcases step53 r (21) with d4x0|d4x0
        ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 13 ζ h.q.hc h.q.he.2 h.q.hv.1 h.q.ha h.bi h.cz av yn hg lm high.w2 wax0 wax1 wax2 d2x0 d4x0
        ·rcases h.uCases with d5x0|⟨d5x0,d5x1,d5x2,d5x3,d5x4⟩
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 14 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz yn lm high.eq g0x0 wax0 wax1 wax2 d0x0 d2x0 d4x0 d5x0
         ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k5 15 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz um ay lm high.w5 g0x0 wax0 wax1 wax2 d0x0 d2x0 d5x2
     ·rcases splitGap53 h.q.hp (by decide) (10) with d2x0|d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 0 ζ h.q.hc h.q.he.2 h.q.ha h.bi h.cz ut yn hg lm high.eq wax0 wax1 wax2 d0x0 d1x0 d2x0
      ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 1 ζ h.q.hc h.q.he.1 h.q.hi h.bi h.cz ut yn high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d2x0
     ·rcases step53 r (21) with d2x0|d2x0
      ·exact False.elim (FQ.f6 lp14fe384025k2 1 h.q.he.2 h.q.ha hg lm d0x0 d1x1 d2x0)
      ·rcases splitGap53 h.q.hp (by decide) (10) with d3x0|d3x0
       ·exact False.elim (FQ.f2 lp14fe384025k1 0 h.q.he.2 d2x0 d3x0)
       ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 2 ζ h.q.hc h.q.hi h.bi h.cz ut ay lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1 d3x0
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 3 ζ h.q.hc h.q.he.1 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1
     ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 3 ζ h.q.hc h.q.he.1 h.bi h.cz ut ay ie lm high.eq g0x0 wax0 wax1 wax2 d0x0 d1x0 d1x1
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 4 ζ h.q.hc h.q.he.2 h.q.hi h.bi h.cz h.pay.pole.1 yn high.eq high.w2 g0x0 wax0 wax1 wax2 d0x0 d0x1 d0x5
   ·rcases se g0x0 wax0 with ⟨eq7,y7⟩|ge8
    ·simp only at y7
     exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 5 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av ay lm high.eq high.w2 g0x0 wax0 y7
    ·exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 6 ζ h.q.hc h.q.hL h.q.he.2 h.q.hi h.bi h.cz ut uv av ay lm high.eq high.w2 g0x0 wax1 ge8
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 7 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 8 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn lm la high.eq high.w2 g0x0 g0x1 y
  ·have y:=rest (by omega)
   simp only[Mode53.spec,gSpec45,pSpec45] at y
   exact Int.not_lt.mp fun ζ=>FQ.f16 lp14fe384025k6 9 ζ h.q.hL h.q.he.2 h.q.hi h.b0 h.so h.cz ut av yn lm la high.eq high.w2 g0x0 g0x1 y
end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
end ProofsLocalPay72PriceProofF3263x34
